import SNFCert.Spike.Data

/-! Spike: list-based executable checker (no Mathlib matrices). -/
namespace SNFCert.Spike

def dot (r c : List Int) : Int := (r.zip c).foldl (fun s p => s + p.1 * p.2) 0
def transpose (M : List (List Int)) : List (List Int) :=
  match M with
  | [] => []
  | r :: _ => (List.range r.length).map fun j => M.map fun row => row.getD j 0
def mul (M N : List (List Int)) : List (List Int) :=
  let Nt := transpose N
  M.map fun r => Nt.map fun c => dot r c
def ident (n : Nat) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

/-- `U A V = D`, `U Uinv = 1`, `V Vinv = 1`. -/
def check (A U V D Ui Vi : List (List Int)) : Bool :=
  mul (mul U A) V == D && mul U Ui == ident U.length && mul V Vi == ident V.length

end SNFCert.Spike
