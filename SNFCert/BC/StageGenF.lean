import SNFCert.BC.Fast
import SNFCert.BC.Groups
import SNFCert.BC.GroupsS4C2S3
import SNFCert.BC.GroupA5
import Std.Data.HashMap

/-!
# Generator of the FAST staged literals (task R9) — UNTRUSTED

`lake env lean --run SNFCert/BC/StageGenF.lean GROUP n DIR [old]` writes the staged evaluation of `T.relationRows n` as a family
of modules `DIR/{Base,SubLits,SubP0..,SubStep,SymLits,SymThm,B0..,Chunks,CoverLits,CovP0..,Glue}.lean`
(module prefix `SNFCert.BC.StageF.<GROUP>` when `DIR = SNFCert/BC/StageF/<GROUP>`), so that `lake` checks the independent parts in parallel.

Differences to `StageGen.lean` (task C7/R1), all of them in the *proofs*, none in the statements that are finally used:
* the subgroup rounds and the chunks are evaluated with `GTab.newOfB` / `chunkF` (packed table, bitmask closure, packed inverses),
  equal to `GTab.newOf` / `GTab.chunk` by `newOfB_eq` / `chunkF_eq` (`SNFCert/BC/Fast.lean`);  the optional last argument `old`
  emits the original statements (`GTab.newOf`, `GTab.chunk`) by direct `decide +kernel` instead (for A/B timing on the same literals);
* `dropTrivialRows` is replaced by `GroupsOK` (mask + pointers), which proves that the final list `rowsL` has exactly the members of
  `T.relationRows n` (`mem_rowsL_iff`) — enough for the presented group (`PresentedGroup.equivOfMemIff`).

Nothing printed here is trusted: if a literal is wrong the corresponding `decide +kernel` fails.
-/

open SNFCert SNFCert.BC

def fN (l : List ℕ) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"
def fNN (l : List (List ℕ)) : String := "[" ++ ", ".intercalate (l.map fN) ++ "]"
def fInt (z : ℤ) : String :=
  match z with
  | Int.ofNat k => s!"Int.ofNat {k}"
  | Int.negSucc k => s!"Int.negSucc {k}"
def fRow (r : SparseRow) : String :=
  "[" ++ ", ".intercalate (r.map fun p => s!"({p.1}, {fInt p.2})") ++ "]"
def fRows (l : List SparseRow) : String :=
  "[" ++ ",\n  ".intercalate (l.map fRow) ++ "]"
def fSym (s : Sym) : String := s!"\{ H := {fN s.H}, Y := {fN s.Y}, β := {fNN s.β} }"
def fGSub (l : List GTab.GSub) : String :=
  "[" ++ ",\n  ".intercalate (l.map fun p => s!"({fN p.1}, {fN p.2})") ++ "]"

def names (pre : String) (k : ℕ) : String :=
  "[" ++ ", ".intercalate ((List.range k).map fun i => s!"{pre}{i}") ++ "]"

def consChain (pre suf : String) (k : ℕ) : String :=
  (List.range k).foldr (fun i acc => s!"(List.Forall₂.cons {pre}{i}{suf} {acc})") "List.Forall₂.nil"

def fBool (b : Bool) : String := if b then "true" else "false"

/-- Decimal numeral of a packed table. -/
def packedList (l : List ℕ) : ℕ := packN l

/-- Split `l` into consecutive pieces of at most `k` elements. -/
partial def chunksOf {α : Type} (k : ℕ) (l : List α) : List (List α) :=
  if l.isEmpty then [] else l.take k :: chunksOf k (l.drop k)

def gen (grp : String) (n : ℕ) (enumName groupImport : String) (T : GTab) (dir : String) (old pieces : Bool) : IO Unit := do
  let pre := s!"SNFCert.BC.StageF.{grp}"
  let D := T.exponent
  let reps := T.cyclicReps
  let S0 : List GTab.GSub := [([], [T.one])]
  let S1 := T.joinStep reps S0
  let S2 := T.joinStep reps S1
  let S3 := T.joinStep reps S2
  let subs := T.subgroups
  let abs := subs.filter fun H => H != [T.one] && T.isAbelian H
  let per := abs.map fun H => (H, T.chars D H, T.ysOfW subs H)
  let symsOf := per.map fun (H, cs, ys) => GTab.symbolsOfHW D n H cs ys
  let syms := T.symbols n
  let k := syms.length
  unless symsOf.flatten == syms do throw (IO.userError "internal: symbols differ")
  unless S3.length == S2.length do throw (IO.userError "internal: subgroup enumeration not at fixpoint after 3 steps")
  let chunks := syms.map (GTab.chunk T D syms)
  -- the fast chunk function agrees with the reference one (interpreter side, sanity only)
  let Pt := packN T.tab.flatten
  let Pi := packN (T.elems.map T.inv)
  unless chunks == syms.map (chunkF T Pt Pi D syms) do throw (IO.userError "internal: chunkF differs from chunk")
  -- row cover data (hash based, interpreter side)
  let gsz := 9
  let ng := (k + gsz - 1) / gsz
  let grpIds : List (List ℕ) := (List.range ng).map fun g => (List.range k).filter fun j => j / gsz == g
  let mut seen : Std.HashMap SparseRow ℕ := {}
  let mut rowsAll : Array SparseRow := #[]
  let mut masks : List (List Bool) := []
  let mut outs : List (List SparseRow) := []
  let mut normsG : List (List SparseRow) := []
  for ids in grpIds do
    let ns := normNE ((ids.map fun j => chunks.getD j []).flatten)
    let mut mk : List Bool := []
    let mut ot : List SparseRow := []
    for r in ns do
      if seen.contains r then mk := mk ++ [false]
      else
        seen := seen.insert r rowsAll.size
        rowsAll := rowsAll.push r
        mk := mk ++ [true]
        ot := ot ++ [r]
    masks := masks ++ [mk]; outs := outs ++ [ot]; normsG := normsG ++ [ns]
  let rowsList := rowsAll.toList
  let ptrs : List (List ℕ) := normsG.map fun ns => ns.map fun r => seen.getD r 0
  -- the reference `relationRows` is quadratic in the interpreter: only compared for small groups (sanity, not trusted)
  if T.size ≤ 24 then
    unless rowsList == T.relationRows n do throw (IO.userError "internal: rows differ from relationRows")
  -- plan of the parts
  let rounds : List (ℕ × List GTab.GSub × List GTab.GSub) := [(1, S0, S1), (2, S1, S2), (3, S2, S3)]
  let subEntries : List (ℕ × ℕ) := rounds.flatMap fun (r, prev, _) => (List.range prev.length).map fun i => (r, i)
  -- the sorting step of each joinStep round, cut into pieces of `pieceSize` elements (each piece = one small theorem)
  let pieceSize := 150
  let lt : GTab.GSub → GTab.GSub → Bool := fun a b => lexLt a.2 b.2
  let stepData : List (ℕ × List (List GTab.GSub) × List (List GTab.GSub)) := rounds.map fun (r, prev, _) =>
    let lr := prev ++ (prev.map (T.newOf reps)).flatten
    let pcs := chunksOf pieceSize lr
    -- accs[k] = insertion of piece k and all later pieces into []
    let accs := (pcs.zip (List.range pcs.length)).foldr (fun (pc, _) (acc : List GTab.GSub × List (List GTab.GSub)) =>
      let a' := pc.foldr (insertBy lt) acc.1
      (a', a' :: acc.2)) (([] : List GTab.GSub), ([] : List (List GTab.GSub))) |>.2
    (r, pcs, accs)
  let stepEntries : List (ℕ × ℕ) := if !pieces then [] else stepData.flatMap fun (r, pcs, _) => (List.range pcs.length).map fun k => (r, k)
  let stepPer := 3
  let stepParts := chunksOf stepPer stepEntries
  let nStepP := stepParts.length
  let subPer := 12
  let subParts := chunksOf subPer subEntries
  let nSubP := subParts.length
  let chunkPer := 30
  let bParts := chunksOf chunkPer (List.range k)
  let nB := bParts.length
  let covPer := 8
  let covParts := chunksOf covPer (List.range ng)
  let nCov := covParts.length
  let allSubP := (List.range nSubP).map fun i => s!"{pre}.SubP{i}"
  let allStepP := (List.range nStepP).map fun i => s!"{pre}.StepP{i}"
  let allB := (List.range nB).map fun i => s!"{pre}.B{i}"
  let allCov := (List.range nCov).map fun i => s!"{pre}.CovP{i}"
  let importsOf (p : String) : List String :=
    if p == "Base" then ["SNFCert.BC.Fast", groupImport]
    else if p == "SubLits" then [s!"{pre}.Base"]
    else if p.startsWith "SubP" then [s!"{pre}.SubLits"]
    else if p == "StepLits" then [s!"{pre}.Base"]
    else if p.startsWith "StepP" then [s!"{pre}.StepLits"]
    else if p == "SubStep" then
      (if pieces then [s!"{pre}.SubLits", s!"{pre}.StepLits"] else [s!"{pre}.SubLits"]) ++ allSubP ++ allStepP
    else if p == "SymLits" then [s!"{pre}.Base"]
    else if p == "SymThm" then [s!"{pre}.SubStep", s!"{pre}.SymLits"]
    else if p.startsWith "B" then [s!"{pre}.SymLits"]
    else if p == "Chunks" then [s!"{pre}.SymLits"] ++ allB
    else if p == "CoverLits" then [s!"{pre}.Chunks"]
    else if p.startsWith "CovP" then [s!"{pre}.CoverLits"]
    else [s!"{pre}.SymThm", s!"{pre}.Chunks"] ++ allCov
  let parts := ["Base", "SubLits"] ++ (if pieces then ["StepLits"] else []) ++ (List.range nSubP).map (s!"SubP{·}") ++
    (List.range nStepP).map (s!"StepP{·}") ++ ["SubStep", "SymLits", "SymThm"] ++
    (List.range nB).map (s!"B{·}") ++ ["Chunks", "CoverLits"] ++ (List.range nCov).map (s!"CovP{·}") ++ ["Glue"]
  let cur ← IO.mkRef "Base"
  let hs ← IO.mkRef ([] : List (String × IO.FS.Handle))
  let out : String → IO Unit := fun t => do
    let p ← cur.get
    match (← hs.get).lookup p with
    | some h => h.putStrLn t
    | none => do
      let h ← IO.FS.Handle.mk s!"{dir}/{p}.lean" .write
      hs.modify ((p, h) :: ·)
      h.putStrLn t
  let outP : String → String → IO Unit := fun p t => do cur.set p; out t
  for p in parts do
    cur.set p
    out s!"-- GENERATED by SNFCert/BC/StageGenF.lean ({grp}, n = {n}, part {p}) -- do not edit; regenerate with scripts/regen_stage_f.sh."
    for i in importsOf p do out s!"import {i}"
    out ""
    out s!"/-! Fast staged evaluation of the model of `BC_{n}({grp})` (task R9, part {p}).  Every `def` is an UNTRUSTED literal;"
    out "every `theorem` states `computation = literal` and is checked by `decide +kernel`. -/"
    out ""
    out s!"namespace SNFCert.BC.StageF.{grp}"
    out "open SNFCert SNFCert.BC"
    out "set_option maxHeartbeats 0"
    out "set_option maxRecDepth 100000"
    out ""
  -- Base
  outP "Base" s!"def tabL : List (List ℕ) :=\n  {fNN T.tab}"
  outP "Base" s!"def T : GTab := ⟨{T.size}, tabL⟩"
  -- NOTE: `GroupEnum.tab_stage` (row-by-row `tab_eq`, Fast.lean) lowers the kernel memory of this step, but assembling its 60
  -- hypotheses was measured to take > 10 CPU-minutes in the elaborator for A5 (not understood), so the one-piece form is emitted.
  outP "Base" s!"theorem tab_eq : {enumName}.tab = T :="
  out s!"  GTab.ext' (by decide +kernel) (by decide +kernel)"
  outP "Base" s!"def Pt : ℕ := {Pt}"
  outP "Base" s!"def Pi : ℕ := {Pi}"
  outP "Base" "theorem packOK : PackOK T Pt := by decide +kernel"
  outP "Base" "theorem invOK : InvOK T Pi := by decide +kernel"
  outP "Base" s!"theorem one_eq : ({T.one} : ℕ) = T.one := by decide +kernel"
  outP "Base" s!"def reps : List ℕ := {fN reps}"
  outP "Base" "theorem reps_eq : T.cyclicReps = reps := by decide +kernel"
  -- Subgroup literals
  outP "SubLits" s!"def subsL : List (List ℕ) :=\n  {fNN subs}"
  outP "SubLits" "def G0_0 : GTab.GSub := ([], [T.one])"
  outP "SubLits" "def S0 : List GTab.GSub := [G0_0]"
  for (r, prev, next) in rounds do
    for (p, i) in prev.zip (List.range prev.length) do
      outP "SubLits" s!"def nw{r}_{i} : List GTab.GSub :=\n  {fGSub (GTab.newOf T reps p)}"
    outP "SubLits" s!"def nws{r} : List (List GTab.GSub) := {names s!"nw{r}_" prev.length}"
    if r < 3 then
      for (g, i) in next.zip (List.range next.length) do
        outP "SubLits" s!"def G{r}_{i} : GTab.GSub := ({fN g.1}, {fN g.2})"
      outP "SubLits" s!"def S{r} : List GTab.GSub := {names s!"G{r}_" next.length}"
  -- SubP: one theorem per known subgroup and round
  for (entries, pi) in subParts.zip (List.range nSubP) do
    for (r, i) in entries do
      let q := r - 1
      if old then
        outP s!"SubP{pi}" s!"theorem nw{r}_{i}_eq : GTab.newOf T reps G{q}_{i} = nw{r}_{i} := by decide +kernel"
      else
        outP s!"SubP{pi}" s!"theorem nw{r}_{i}_eq : GTab.newOf T reps G{q}_{i} = nw{r}_{i} :="
        out s!"  (GTab.newOfB_eq packOK one_eq reps _).symm.trans (by decide +kernel : T.newOfB Pt {T.one} reps G{q}_{i} = nw{r}_{i})"
  if pieces then
      for (r, pcs, accs) in stepData do
      for (pc, k) in pcs.zip (List.range pcs.length) do
        outP "StepLits" s!"def P{r}_{k} : List GTab.GSub :=\n  {fGSub pc}"
        outP "StepLits" s!"def A{r}_{k} : List GTab.GSub :=\n  {fGSub (accs.getD k [])}"
    for (entries, pi) in stepParts.zip (List.range nStepP) do
      for (r, k) in entries do
        let m := (stepData.find? (·.1 == r)).map (·.2.1.length) |>.getD 0
        let nxt := if k + 1 == m then "[]" else s!"A{r}_{k+1}"
        outP s!"StepP{pi}" s!"theorem ins{r}_{k} : insAll P{r}_{k} {nxt} = A{r}_{k} := by decide +kernel"
  -- SubStep
  if !pieces then
    for (r, prev, _) in rounds do
      let q := r - 1
      outP "SubStep" s!"theorem nws{r}_eq : List.Forall₂ (fun p c => GTab.newOf T reps p = c) S{q} nws{r} :="
      out s!"  {consChain s!"nw{r}_" "_eq" prev.length}"
      if r < 3 then
        outP "SubStep" s!"theorem step{r} : T.joinStep reps S{q} = S{r} :="
        out s!"  GTab.joinStep_stage nws{r}_eq (by decide +kernel)"
      else
        outP "SubStep" s!"theorem step{r} : ((T.joinStep reps S{q}).length == S{q}.length) = true :="
        out s!"  GTab.joinStep_length_stage nws{r}_eq (by decide +kernel)"
  else
      for (r, prev, _) in rounds do
      let q := r - 1
      let m := (stepData.find? (·.1 == r)).map (·.2.1.length) |>.getD 0
      outP "SubStep" s!"theorem nws{r}_eq : List.Forall₂ (fun p c => GTab.newOf T reps p = c) S{q} nws{r} :="
      out s!"  {consChain s!"nw{r}_" "_eq" prev.length}"
      let nested := (List.range m).foldr (fun k acc => if acc == "" then s!"P{r}_{k}" else s!"P{r}_{k} ++ ({acc})") ""
      outP "SubStep" s!"theorem split{r} : S{q} ++ nws{r}.flatten = {nested} := by decide +kernel"
      let rws := ", ".intercalate ((List.replicate (m - 1) "insAll_append") ++ ((List.range m).reverse.map fun k => s!"ins{r}_{k}"))
      if r < 3 then
        outP "SubStep" s!"theorem fin{r} : GTab.joinFinish (S{q} ++ nws{r}.flatten) = S{r} := by"
        out s!"  rw [split{r}, joinFinish_eq_insAll, {rws}]"
        out s!"  decide +kernel"
        outP "SubStep" s!"theorem step{r} : T.joinStep reps S{q} = S{r} :="
        out s!"  GTab.joinStep_stage nws{r}_eq fin{r}"
      else
        outP "SubStep" s!"theorem fin{r} : ((GTab.joinFinish (S{q} ++ nws{r}.flatten)).length == S{q}.length) = true := by"
        out s!"  rw [split{r}, joinFinish_eq_insAll, {rws}]"
        out s!"  decide +kernel"
        outP "SubStep" s!"theorem step{r} : ((T.joinStep reps S{q}).length == S{q}.length) = true :="
        out s!"  GTab.joinStep_length_stage nws{r}_eq fin{r}"
  outP "SubStep" s!"theorem subgroups_eq : T.subgroups = subsL :="
  out s!"  GTab.subgroups_stage (f := {T.size - 3}) (by decide +kernel) reps_eq step1 step2 step3 (by decide +kernel) (by decide +kernel) |>.trans (by decide +kernel)"
  -- Sym literals
  for (H, i) in abs.zip (List.range abs.length) do
    outP "SymLits" s!"def H{i} : List ℕ := {fN H}"
  outP "SymLits" s!"def absL : List (List ℕ) := {names "H" abs.length}"
  let mut idx := 0
  for (H, cs, ys) in per do
    let i := idx
    outP "SymLits" s!"-- abelian subgroup {i}: order {H.length}"
    outP "SymLits" s!"def cs{i} : List Chr := {fNN cs}"
    outP "SymLits" s!"def ys{i} : List (List ℕ) := {fNN ys}"
    idx := idx + 1
  let mut sidx := 0
  for (ss, i) in symsOf.zip (List.range symsOf.length) do
    let mut ids : List ℕ := []
    for s in ss do
      outP "SymLits" s!"def sym{sidx} : Sym := {fSym s}"
      ids := ids ++ [sidx]
      sidx := sidx + 1
    outP "SymLits" s!"def syms{i} : List Sym := [{", ".intercalate (ids.map fun j => s!"sym{j}")}]"
  outP "SymLits" s!"def symsAll : List Sym := {names "sym" k}"
  -- SymThm
  outP "SymThm" s!"theorem exp_eq : T.exponent = {D} := by decide +kernel"
  outP "SymThm" s!"theorem abs_eq : (subsL.filter fun H => H != [T.one] && T.isAbelian H) = absL := by decide +kernel"
  for i in List.range per.length do
    outP "SymThm" s!"theorem cs{i}_eq : T.chars {D} H{i} = cs{i} := by decide +kernel"
    outP "SymThm" s!"theorem ys{i}_eq : T.ysOf H{i} = ys{i} := GTab.ysOf_stage subgroups_eq (by decide +kernel)"
  for i in List.range per.length do
    outP "SymThm" s!"theorem symsOf{i}_eq : T.symbolsOfH {D} {n} H{i} = syms{i} :="
    out s!"  GTab.symbolsOfH_stage cs{i}_eq ys{i}_eq (by decide +kernel)"
  outP "SymThm" s!"theorem symbols_eq : T.symbols {n} = symsAll :="
  out s!"  GTab.symbols_stage subgroups_eq exp_eq abs_eq"
  out s!"    ((GTab.flatMap_stage _ absL {names "syms" per.length} {consChain "symsOf" "_eq" per.length}).trans (by decide +kernel))"
  outP "SymThm" s!"theorem symbols_length : symsAll.length = {k} := by decide +kernel"
  -- chunks
  for (ids, bi) in bParts.zip (List.range nB) do
    for j in ids do
      outP s!"B{bi}" s!"def c{j} : List SparseRow :=\n  {fRows (chunks.getD j [])}"
    for j in ids do
      if old then
        outP s!"B{bi}" s!"theorem c{j}_eq : GTab.chunk T {D} symsAll sym{j} = c{j} := by decide +kernel"
      else
        outP s!"B{bi}" s!"theorem c{j}_eq : GTab.chunk T {D} symsAll sym{j} = c{j} :="
        out s!"  (chunkF_eq packOK invOK {D} symsAll sym{j}).symm.trans (by decide +kernel : chunkF T Pt Pi {D} symsAll sym{j} = c{j})"
  outP "Chunks" s!"def chunksL : List (List SparseRow) := {names "c" k}"
  outP "Chunks" s!"theorem chunks_eq : List.Forall₂ (fun s c => GTab.chunk T {D} symsAll s = c) symsAll chunksL :="
  out s!"  {consChain "c" "_eq" k}"
  outP "Chunks" s!"/-- No lookup `colOf` failed: all columns of the *raw* rows (before normalisation) are below `#symbols`. -/"
  outP "Chunks" s!"theorem chunks_inRange : chunksL.all (fun c => c.all (SparseRow.inRange {k})) = true := by decide +kernel"
  -- cover literals
  for g in List.range ng do
    let ids := grpIds.getD g []
    outP "CoverLits" s!"def grp{g} : List (List SparseRow) := [{", ".intercalate (ids.map fun j => s!"c{j}")}]"
    outP "CoverLits" s!"def mask{g} : List Bool := [{", ".intercalate ((masks.getD g []).map fBool)}]"
    outP "CoverLits" s!"def ptr{g} : List ℕ := {fN (ptrs.getD g [])}"
    outP "CoverLits" s!"def out{g} : List SparseRow :=\n  {fRows (outs.getD g [])}"
  outP "CoverLits" s!"def rowsL : List SparseRow := [{", ".intercalate ((List.range ng).map fun g => s!"out{g}")}].flatten"
  outP "CoverLits" s!"def grps : List (List (List SparseRow)) := {names "grp" ng}"
  outP "CoverLits" s!"def outsL : List (List SparseRow) := {names "out" ng}"
  outP "CoverLits" s!"def masksL : List (List Bool) := {names "mask" ng}"
  outP "CoverLits" s!"def ptrsL : List (List ℕ) := {names "ptr" ng}"
  for (gids, ci) in covParts.zip (List.range nCov) do
    for g in gids do
      outP s!"CovP{ci}" s!"theorem gok{g} : GroupOK rowsL grp{g} out{g} mask{g} ptr{g} = true := by decide +kernel"
  -- Glue
  outP "Glue" s!"theorem rows_ok : GroupsOK rowsL grps outsL masksL ptrsL = true :="
  out s!"  {(List.range ng).foldr (fun g acc => s!"(GroupsOK_cons gok{g} {acc})") "(GroupsOK_nil rowsL)"}"
  outP "Glue" s!"theorem chunks_split : chunksL = grps.flatten := rfl"
  outP "Glue" s!"theorem rowsL_flat : rowsL = outsL.flatten := rfl"
  outP "Glue" s!"/-- **The members of the staged list are the members of the model's `relationRows`.** -/"
  outP "Glue" s!"theorem rows_mem : ∀ x, x ∈ rowsL ↔ x ∈ T.relationRows {n} :="
  out s!"  mem_relationRows_stage symbols_eq exp_eq chunks_eq chunks_split rowsL_flat rows_ok"
  outP "Glue" s!"theorem rows_length : rowsL.length = {rowsList.length} := by decide +kernel"
  for p in parts do
    cur.set p
    out s!"end SNFCert.BC.StageF.{grp}"
  for (_, h) in (← hs.get) do h.flush
  IO.eprintln s!"[gen] {grp} n={n}: |G|={T.size} subgroups={subs.length} abelian={abs.length} symbols={k} raw chunk rows={(chunks.map List.length).sum} rows={rowsList.length} parts={parts.length}"

def main (args : List String) : IO UInt32 := do
  let grp0 := args.getD 0 "C2xS3"
  let n := (args.getD 1 "2").toNat!
  let dir := args.getD 2 "."
  -- a group name with suffix `old` (e.g. `S4old`) emits the original statements, for A/B timing on the same literals
  let old := grp0.endsWith "old" || args.getD 3 "" == "old"
  -- `pieces` (4th argument): cut the sorting step of `joinStep` into pieces (StepLits/StepP*); default off
  let pieces := args.getD 3 "" == "pieces" || args.getD 4 "" == "pieces"
  let grp := grp0
  let base := if grp0.endsWith "old" then grp0.dropEnd 3 |>.toString else grp0
  match base with
  | "C2xS3" => gen grp n "c2s3E" "SNFCert.BC.GroupsS4C2S3" c2s3E.tab dir old pieces
  | "S4" => gen grp n "s4E" "SNFCert.BC.GroupsS4C2S3" s4E.tab dir old pieces
  | "A5" => gen grp n "a5E" "SNFCert.BC.GroupA5" a5E.tab dir old pieces
  | _ => throw (IO.userError s!"unknown group {grp}")
  return 0
