# R3 — generated tables (output of `python3 scripts/bc_explore.py`, all sections)

Generated from data/bc_table.csv and direct bc52.py computations; see R3_explore.md for interpretation and labels.

## cd(G) and cd_Q(G): lower bounds from the table

`cd` = largest n with BC_n(G) != 0 among the computed n (all of 1..maxn computed).  It equals cd(G) iff BC_m = 0 for all m > n; the table can only show one or two further zeros, so cd is a COMPUTED lower bound that is exact if BC_n never 'comes back'.

- groups: 256
- complete (>=1 zero after last nonzero): 122
- strict (>=2 zeros): 102
- cdQ-complete: 155
- groups where some BC_n = 0 but BC_n' != 0 for a larger computed n': none
- groups where the free rank of BC_n is 0 but positive for a larger computed n': none


## Conjecture 4.2 (Paper §4, as printed): cd(G) <= log2|H|, cd_Q(G) <= log3|H| + 1,  H maximal abelian

READ (docs/paper_notes/02, §4.5; arXiv blocked, so not re-read in the PDF): 'Let G be finite and H a maximal abelian subgroup. Then cd(G) <= log2(|H|), cd_Q(G) <= log3(|H|)+1.'  The statement does not say which maximal abelian H, so we test three readings: |H| = a(G) the LARGEST order of an abelian subgroup (the reading used in the student's notes), |H| = the SMALLEST order of a maximal abelian subgroup (the reading 'for every maximal H'), and the SECOND-largest.

Integral bounds evaluated on the 122 groups whose cd is bracketed (one computed zero after the last nonzero n); rational bounds on the 155 groups with cd_Q bracketed.

| reading of H | bound | groups violating | #violations |
|---|---|---|---|
| largest (a(G)) | cd <= log2|H|  (literal) | C3, D3, S3, C7, D7, F7_3, AGL1_7, PSL27 | 8 |
| largest (a(G)) | cd <= ceil(log2|H|) | - | 0 |
| largest (a(G)) | cd <= floor(log2|H|)+1 | - | 0 |
| largest (a(G)) | cd <= log2|H| + 1 | - | 0 |
| largest (a(G)) | cd <= floor(log2(|H|+1))  [guess] | - | 0 |
| largest (a(G)) | cdQ <= log3|H|+1  (literal) | - | 0 |
| largest (a(G)) | cdQ <= ceil(log3|H|)+1 | - | 0 |
| largest (a(G)) | cdQ <= floor(log3|H|)+1 | - | 0 |
| smallest maximal abelian | cd <= log2|H|  (literal) | C3, D3, S3, C7, D5, A4, D7, D8, Dic4, SD16, C3^2:C2, D9, S3xC3, D10 ... | 57 |
| smallest maximal abelian | cd <= ceil(log2|H|) | D3, S3, D5, D7, D8, Dic4, SD16, C3^2:C2, D9, D10, D5xC2, Dic5, F7_3, D11 ... | 40 |
| smallest maximal abelian | cd <= floor(log2|H|)+1 | D7, C3^2:C2, D9, F7_3, D11, D13, D15, D16, Dic8, D17, D19, F13_3, D20, Dic10 ... | 18 |
| smallest maximal abelian | cd <= log2|H| + 1 | D7, C3^2:C2, D9, F7_3, D11, D13, D15, D16, Dic8, D17, D19, F13_3, D20, Dic10 ... | 18 |
| smallest maximal abelian | cd <= floor(log2(|H|+1))  [guess] | D3, S3, D5, D7, D8, Dic4, SD16, C3^2:C2, D9, S3xC3, D10, D5xC2, Dic5, F7_3 ... | 51 |
| smallest maximal abelian | cdQ <= log3|H|+1  (literal) | C3^2:C2, D9, S3xC3, D11, D12, Dic6, D13, D14, D7xC2, Dic7, D15, D5xC3, D16, Dic8 ... | 47 |
| smallest maximal abelian | cdQ <= ceil(log3|H|)+1 | C3^2:C2, D9, D11, D13, D15, D17, D19, D21, D23, D25, D27, F19_3, D29 | 13 |
| smallest maximal abelian | cdQ <= floor(log3|H|)+1 | C3^2:C2, D9, S3xC3, D11, D12, Dic6, D13, D14, D7xC2, Dic7, D15, D5xC3, D16, Dic8 ... | 47 |

Smallest counterexamples to the literal integer statement cd(G) <= log2 a(G) (cd is a lower bound for cd(G), so these ARE counterexamples whenever the displayed BC_n != 0):

| G | order | a(G) | log2 a(G) | cd (lower bound) |
|---|---|---|---|---|
| C3 | 3 | 3 | 1.58 | 2 |
| D3 | 6 | 3 | 1.58 | 2 |
| S3 | 6 | 3 | 1.58 | 2 |
| C7 | 7 | 7 | 2.81 | 3 |
| D7 | 14 | 7 | 2.81 | 3 |
| F7_3 | 21 | 7 | 2.81 | 3 |
| AGL1_7 | 42 | 7 | 2.81 | 3 |
| PSL27 | 168 | 7 | 2.81 | 3 |

Genuine counterexamples from LOWER bounds, over ALL groups in the table (complete or not):

- cd > log2 a (literal integral): 8 groups; values of a(G) involved: [3, 7]; examples: C3(a=3,cd>=2), D3(a=3,cd>=2), S3(a=3,cd>=2), AGL1_7(a=7,cd>=3), C7(a=7,cd>=3), D7(a=7,cd>=3), F7_3(a=7,cd>=3), PSL27(a=7,cd>=3)
- cd > ceil(log2 a): 0 groups; values of a(G) involved: []; examples: 
- cd > floor(log2(a+1)): 0 groups; values of a(G) involved: []; examples: 
- cdQ > log3 a + 1 (literal rational): 0 groups; values of a(G) involved: []; examples: 

Tightness: groups: 122; cd = floor(log2(a+1)): 101; cd = ceil(log2 a): 40 | groups: 155; cdQ = floor(log3 a)+1: 98
values of a(G) for which cd = floor(log2(a+1)) is attained by some group: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20]
values of a(G) for which cdQ = floor(log3 a)+1 is attained by some group: [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

Largest cd observed for each value of a(G) (complete data only):

| a | log2 a | ceil(log2 a) | max cd | achieved by | max cd_Q | log3 a + 1 |
|---|---|---|---|---|---|---|
| 2 | 1.00 | 1 | 1 | C2 | 1 | 1.63 |
| 3 | 1.58 | 2 | 2 | C3, D3, S3 | 2 | 2.00 |
| 4 | 2.00 | 2 | 2 | A4, C4, D4, S4, Dic2 | 2 | 2.26 |
| 5 | 2.32 | 3 | 2 | A5, C5, D5, AGL1_5 | 2 | 2.46 |
| 6 | 2.58 | 3 | 2 | C6, D6, S5, Dic3, SL23 | 2 | 2.63 |
| 7 | 2.81 | 3 | 3 | C7, D7, F7_3, PSL27, AGL1_7 | 2 | 2.77 |
| 8 | 3.00 | 3 | 3 | C8, D8, M16, Dic4, SD16 | 2 | 2.89 |
| 9 | 3.17 | 4 | 3 | A6, C9, D9, S6, ASL23 | 3 | 3.00 |
| 10 | 3.32 | 4 | 3 | C10, D10, Dic5, A5xC2, D5xC2 | 2 | 3.10 |
| 11 | 3.46 | 4 | 3 | C11, D11, F11_5, AGL1_11 | 3 | 3.18 |
| 12 | 3.58 | 4 | 3 | C12, D12, Dic6, A4xC3, A4xS3 | 3 | 3.26 |
| 13 | 3.70 | 4 | 3 | C13, D13, F13_3, F13_4, F13_6 | 3 | 3.33 |
| 14 | 3.81 | 4 | 3 | C14, D14, Dic7, D7xC2 | 3 | 3.40 |
| 15 | 3.91 | 4 | 3 | C15, D15, D5xC3, S3xC5 | 3 | 3.46 |
| 16 | 4.00 | 4 | 4 | C16, D16, Dic8, C2xC8, C4xC4 | 3 | 3.52 |
| 17 | 4.09 | 5 | 3 | C17, D17, F17_4 | 3 | 3.58 |
| 18 | 4.17 | 5 | 3 | C18, D18, Dic9, C3xC6, Dic3xC3 | 3 | 3.63 |
| 19 | 4.25 | 5 | 3 | C19, D19, F19_3 | 3 | 3.68 |
| 20 | 4.32 | 5 | 4 | C20, D20, D4xC5, Dic10, C2xC10 | 3 | 3.73 |
| 21 | 4.39 | 5 | 3 | C21, D21, D7xC3 | 3 | 3.77 |
| 23 | 4.52 | 5 | 3 | C23, D23 | 3 | 3.85 |

## Proposition 4.1: BC_n(G) = 0 for n >= l + a - 1.  How sharp?

READ (Paper §4.4, Prop. 4.1; docs/paper_notes/02 §4.4): l = maximal ORDER OF AN ELEMENT of G, a = maximal order of an abelian subgroup; BC_n(G) = 0 for n >= l + a - 1 (the proof uses relation (4.3), taken from [8]).  Table below uses exactly this l (column `max_element_order` of data/group_invariants.csv).

| G | order | l | a | l+a-1 | cd (lower bd) | first n with 2 zeros | slack = (l+a-1) - cd |
|---|---|---|---|---|---|---|---|
| C2 | 2 | 2 | 2 | 3 | 1 | 2 | 2 |
| C3 | 3 | 3 | 3 | 5 | 2 | 3 | 3 |
| C2xC2 | 4 | 2 | 4 | 5 | 2 | 3 | 3 |
| C4 | 4 | 4 | 4 | 7 | 2 | 3 | 5 |
| C5 | 5 | 5 | 5 | 9 | 2 | 3 | 7 |
| C6 | 6 | 6 | 6 | 11 | 2 | 3 | 9 |
| D3 | 6 | 3 | 3 | 5 | 2 | 3 | 3 |
| S3 | 6 | 3 | 3 | 5 | 2 | 3 | 3 |
| C7 | 7 | 7 | 7 | 13 | 3 | 4 | 10 |
| C2xC2xC2 | 8 | 2 | 8 | 9 | 3 | 4 | 6 |
| C2xC4 | 8 | 4 | 8 | 11 | 3 | 4 | 8 |
| C8 | 8 | 8 | 8 | 15 | 3 | 4 | 12 |
| D4 | 8 | 4 | 4 | 7 | 2 | 3 | 5 |
| Dic2 | 8 | 4 | 4 | 7 | 2 | 3 | 5 |
| C3xC3 | 9 | 3 | 9 | 11 | 3 | 4 | 8 |
| C9 | 9 | 9 | 9 | 17 | 3 | 4 | 14 |
| C10 | 10 | 10 | 10 | 19 | 3 | 4 | 16 |
| D5 | 10 | 5 | 5 | 9 | 2 | 3 | 7 |
| C11 | 11 | 11 | 11 | 21 | 3 | 4 | 18 |
| A4 | 12 | 3 | 4 | 6 | 2 | 3 | 4 |
| C12 | 12 | 12 | 12 | 23 | 3 | 4 | 20 |
| C2xC6 | 12 | 6 | 12 | 17 | 3 | 4 | 14 |
| D6 | 12 | 6 | 6 | 11 | 2 | 3 | 9 |
| Dic3 | 12 | 6 | 6 | 11 | 2 | 3 | 9 |
| S3xC2 | 12 | 6 | 6 | 11 | 2 | 3 | 9 |
| C13 | 13 | 13 | 13 | 25 | 3 | 4 | 22 |
| C14 | 14 | 14 | 14 | 27 | 3 | 4 | 24 |
| D7 | 14 | 7 | 7 | 13 | 3 | 4 | 10 |
| C15 | 15 | 15 | 15 | 29 | 3 | 4 | 26 |
| C16 | 16 | 16 | 16 | 31 | 4 | 5 | 27 |
| C2^2:C4 | 16 | 4 | 8 | 11 | 3 | 4 | 8 |
| C2xC2xC2xC2 | 16 | 2 | 16 | 17 | 4 | 5 | 13 |
| C2xC2xC4 | 16 | 4 | 16 | 19 | 4 | 5 | 15 |
| C2xC8 | 16 | 8 | 16 | 23 | 4 | 5 | 19 |
| C4:C4 | 16 | 4 | 8 | 11 | 3 | 4 | 8 |
| C4xC4 | 16 | 4 | 16 | 19 | 4 | 5 | 15 |
| D4xC2 | 16 | 4 | 8 | 11 | 3 | 4 | 8 |
| D8 | 16 | 8 | 8 | 15 | 3 | 4 | 12 |
| Dic4 | 16 | 8 | 8 | 15 | 3 | 4 | 12 |
| M16 | 16 | 8 | 8 | 15 | 3 | 4 | 12 |
| Q8xC2 | 16 | 4 | 8 | 11 | 3 | 4 | 8 |
| SD16 | 16 | 8 | 8 | 15 | 3 | 4 | 12 |
| C17 | 17 | 17 | 17 | 33 | 3 | 4 | 30 |
| C18 | 18 | 18 | 18 | 35 | 3 | 4 | 32 |
| C3^2:C2 | 18 | 3 | 9 | 11 | 3 | 4 | 8 |
| C3xC6 | 18 | 6 | 18 | 23 | 3 | 4 | 20 |
| D9 | 18 | 9 | 9 | 17 | 3 | 4 | 14 |
| S3xC3 | 18 | 6 | 9 | 14 | 3 | 4 | 11 |
| C19 | 19 | 19 | 19 | 37 | 3 | 4 | 34 |
| AGL1_5 | 20 | 5 | 5 | 9 | 2 | 3 | 7 |
| C20 | 20 | 20 | 20 | 39 | 4 | 5 | 35 |
| C2xC10 | 20 | 10 | 20 | 29 | 4 | 5 | 25 |
| D10 | 20 | 10 | 10 | 19 | 3 | 4 | 16 |
| D5xC2 | 20 | 10 | 10 | 19 | 3 | 4 | 16 |
| Dic5 | 20 | 10 | 10 | 19 | 3 | 4 | 16 |
| C21 | 21 | 21 | 21 | 41 | 3 | 4 | 38 |
| F7_3 | 21 | 7 | 7 | 13 | 3 | 4 | 10 |
| D11 | 22 | 11 | 11 | 21 | 3 | 4 | 18 |
| C23 | 23 | 23 | 23 | 45 | 3 | 4 | 42 |
| A4xC2 | 24 | 6 | 8 | 13 | 3 | 4 | 10 |

(first 60 of 122 complete groups shown; sorted by order)

smallest slack over all complete groups: (2, 'C2')
ratio (l+a-1)/(cd) , median: 5.666666666666667

## Dihedral groups: the formula for BC_2(D_p)

READ (Paper §6.2, 'computer experiments suggest', p >= 5 prime): BC_2(D_p) = Z^{(p-5)(p-7)/24} x (Z/2)^{(p-3)/2} x Z/((p^2-1)/12).

| p | agrees with the formula | BC_2(D_p) computed |
|---|---|---|
| 5 | yes | (Z/2)^2 |
| 7 | yes | (Z/2)^2 x Z/4 |
| 11 | yes | (Z/2)^5 x Z/5 x Z |
| 13 | yes | (Z/2)^6 x Z/7 x Z^2 |
| 17 | yes | (Z/2)^7 x Z/8 x Z/3 x Z^5 |
| 19 | yes | (Z/2)^9 x Z/3 x Z/5 x Z^7 |
| 23 | yes | (Z/2)^10 x Z/4 x Z/11 x Z^12 |
| 29 | yes | (Z/2)^14 x Z/5 x Z/7 x Z^22 |
| 31 | yes | (Z/2)^14 x Z/16 x Z/5 x Z^26 |
| 37 | yes | (Z/2)^18 x Z/3 x Z/19 x Z^40 |
| 41 | yes | (Z/2)^19 x Z/4 x Z/5 x Z/7 x Z^51 |
| 43 | yes | (Z/2)^21 x Z/7 x Z/11 x Z^57 |
| 47 | yes | (Z/2)^22 x Z/8 x Z/23 x Z^70 |
| 53 | yes | (Z/2)^26 x Z/9 x Z/13 x Z^92 |
| 59 | yes | (Z/2)^29 x Z/5 x Z/29 x Z^117 |
| 61 | yes | (Z/2)^30 x Z/5 x Z/31 x Z^126 |
| 67 | yes | (Z/2)^33 x Z/11 x Z/17 x Z^155 |
| 71 | yes | (Z/2)^34 x Z/4 x Z/3 x Z/5 x Z/7 x Z^176 |
| 73 | yes | (Z/2)^35 x Z/4 x Z/3 x Z/37 x Z^187 |
| 79 | yes | (Z/2)^38 x Z/8 x Z/5 x Z/13 x Z^222 |
| 83 | yes | (Z/2)^41 x Z/7 x Z/41 x Z^247 |
| 89 | yes | (Z/2)^43 x Z/4 x Z/3 x Z/5 x Z/11 x Z^287 |
| 97 | yes | (Z/2)^47 x Z/16 x Z/49 x Z^345 |
| 101 | yes | (Z/2)^50 x Z/25 x Z/17 x Z^376 |
| 103 | yes | (Z/2)^50 x Z/4 x Z/13 x Z/17 x Z^392 |
| 107 | yes | (Z/2)^53 x Z/9 x Z/53 x Z^425 |
| 109 | yes | (Z/2)^54 x Z/9 x Z/5 x Z/11 x Z^442 |
| 113 | yes | (Z/2)^55 x Z/8 x Z/7 x Z/19 x Z^477 |

agree for 28 of 28 primes 5 <= p <= 113.

### D_n for every n (not only primes)

Consequence of Thm 5.2 (classes [C_d, C_e], d | e | n, d >= 3, with N_G(C_d) = G acting by +-1; for n even also the Klein-four subgroups) -- CONJECTURE/COMPUTED, the extra term for n even is read off from the data:

    BC_2(D_n) = (Z/2)^{2 [n even]}  (+)  (+)_{d | n, d >= 3}  ( B_2(Z/d)/(-1) )^{tau(n/d)}

formula tested for all n = 3..60 (58 values): holds for 58; failures: none
(The formula is a presentation of the computed numbers through the same Thm 5.2 machinery, so it checks the class bookkeeping, not the definition; what it adds is that the Klein four-groups always contribute exactly (Z/2)^2.)

## B_2(Z/p): free rank and torsion (primes 5 <= p <= 211)

| p | p mod 24 | rank | (p-1)/2+(p-5)(p-7)/24 | torsion | order of torsion | (p^2-1)/24 | 2-part extra |
|---|---|---|---|---|---|---|---|
| 5 | 5 | 2 | 2 | 0 | 1 | 1 | 1 |
| 7 | 7 | 3 | 3 | Z/2 | 2 | 2 | 1 |
| 11 | 11 | 6 | 6 | Z/5 | 5 | 5 | 1 |
| 13 | 13 | 8 | 8 | Z/7 | 7 | 7 | 1 |
| 17 | 17 | 13 | 13 | Z/3 x Z/8 | 24 | 12 | 2 |
| 19 | 19 | 16 | 16 | Z/3 x Z/5 | 15 | 15 | 1 |
| 23 | 23 | 23 | 23 | Z/2 x Z/11 | 22 | 22 | 1 |
| 29 | 5 | 36 | 36 | Z/5 x Z/7 | 35 | 35 | 1 |
| 31 | 7 | 41 | 41 | (Z/2)^2 x Z/5 x Z/8 | 160 | 40 | 4 |
| 37 | 13 | 58 | 58 | Z/3 x Z/19 | 57 | 57 | 1 |
| 41 | 17 | 71 | 71 | Z/4 x Z/5 x Z/7 | 140 | 70 | 2 |
| 43 | 19 | 78 | 78 | (Z/2)^2 x Z/7 x Z/11 | 308 | 77 | 4 |
| 47 | 23 | 93 | 93 | Z/4 x Z/23 | 92 | 92 | 1 |
| 53 | 5 | 118 | 118 | Z/9 x Z/13 | 117 | 117 | 1 |
| 59 | 11 | 146 | 146 | Z/5 x Z/29 | 145 | 145 | 1 |
| 61 | 13 | 156 | 156 | Z/5 x Z/31 | 155 | 155 | 1 |
| 67 | 19 | 188 | 188 | Z/11 x Z/17 | 187 | 187 | 1 |
| 71 | 23 | 211 | 211 | Z/2 x Z/3 x Z/5 x Z/7 | 210 | 210 | 1 |
| 73 | 1 | 223 | 223 | (Z/2)^4 x Z/3 x Z/37 | 1776 | 222 | 8 |
| 79 | 7 | 261 | 261 | Z/4 x Z/5 x Z/13 | 260 | 260 | 1 |
| 83 | 11 | 288 | 288 | Z/7 x Z/41 | 287 | 287 | 1 |
| 89 | 17 | 331 | 331 | (Z/2)^4 x Z/3 x Z/5 x Z/11 | 2640 | 330 | 8 |
| 97 | 1 | 393 | 393 | Z/16 x Z/49 | 784 | 392 | 2 |
| 101 | 5 | 426 | 426 | Z/17 x Z/25 | 425 | 425 | 1 |
| 103 | 7 | 443 | 443 | Z/2 x Z/13 x Z/17 | 442 | 442 | 1 |
| 107 | 11 | 478 | 478 | Z/9 x Z/53 | 477 | 477 | 1 |
| 109 | 13 | 496 | 496 | (Z/2)^2 x Z/5 x Z/9 x Z/11 | 1980 | 495 | 4 |
| 113 | 17 | 533 | 533 | (Z/2)^2 x Z/7 x Z/8 x Z/19 | 4256 | 532 | 8 |
| 127 | 7 | 673 | 673 | (Z/2)^8 x Z/3 x Z/7 x Z/32 | 172032 | 672 | 256 |
| 131 | 11 | 716 | 716 | Z/5 x Z/11 x Z/13 | 715 | 715 | 1 |
| 137 | 17 | 783 | 783 | Z/4 x Z/17 x Z/23 | 1564 | 782 | 2 |
| 139 | 19 | 806 | 806 | Z/5 x Z/7 x Z/23 | 805 | 805 | 1 |
| 149 | 5 | 926 | 926 | Z/25 x Z/37 | 925 | 925 | 1 |
| 151 | 7 | 951 | 951 | (Z/2)^5 x Z/19 x Z/25 | 15200 | 950 | 16 |
| 157 | 13 | 1028 | 1028 | (Z/2)^2 x Z/13 x Z/79 | 4108 | 1027 | 4 |
| 163 | 19 | 1108 | 1108 | Z/27 x Z/41 | 1107 | 1107 | 1 |
| 167 | 23 | 1163 | 1163 | Z/2 x Z/7 x Z/83 | 1162 | 1162 | 1 |
| 173 | 5 | 1248 | 1248 | Z/29 x Z/43 | 1247 | 1247 | 1 |
| 179 | 11 | 1336 | 1336 | Z/3 x Z/5 x Z/89 | 1335 | 1335 | 1 |
| 181 | 13 | 1366 | 1366 | Z/3 x Z/5 x Z/7 x Z/13 | 1365 | 1365 | 1 |
| 191 | 23 | 1521 | 1521 | Z/5 x Z/16 x Z/19 | 1520 | 1520 | 1 |
| 193 | 1 | 1553 | 1553 | Z/32 x Z/97 | 3104 | 1552 | 2 |
| 197 | 5 | 1618 | 1618 | Z/3 x Z/11 x Z/49 | 1617 | 1617 | 1 |
| 199 | 7 | 1651 | 1651 | Z/2 x Z/3 x Z/11 x Z/25 | 1650 | 1650 | 1 |
| 211 | 19 | 1856 | 1856 | Z/5 x Z/7 x Z/53 | 1855 | 1855 | 1 |

free rank = (p-1)/2 + (p-5)(p-7)/24 fails for: none
odd part of the torsion = Z/(odd part of (p^2-1)/24) (as a group, i.e. cyclic of that exact order) fails for: none
primes where |torsion| != (p^2-1)/24 (factor in last column): [(17, '2'), (31, '4'), (41, '2'), (43, '4'), (73, '8'), (89, '8'), (97, '2'), (109, '4'), (113, '8'), (127, '256'), (137, '2'), (151, '16'), (157, '4'), (193, '2')]

## Free rank of B_2(Z/N) and of B_2(Z/N)/(-1) versus the modular curve X_1(N)

Background READ from the paper: rank B_2([C_p,C_p]) is related to X_1(p) [Paper §6.2, citing KPT §11]. g(X_1(N)) and the number of cusps c(N) below are standard facts about X_1(N) (N >= 5), used only as arithmetic functions; nothing about modular curves is proved here.

CONJECTURE B2: rank B_2(Z/N) = g(X_1(N)) + c(N) - phi(N)/2 - delta(N),  delta = 0 (N odd), phi(N)/2 (N = 2 mod 4), phi(N)/4 (4 | N).
CONJECTURE B2q: rank B_2(Z/N)/(-1) = g(X_1(N)) + (c(N) - phi(N))/2 - delta(N)   (so the difference is c(N)/2).

| N | rank B_2(Z/N) | g | c | phi | formula B2 | ok | rank B_2(Z/N)/(-1) | formula B2q | ok |
|---|---|---|---|---|---|---|---|---|---|
| 5 | 2 | 0 | 4 | 4 | 2 | yes | 0 | 0 | yes |
| 6 | 2 | 0 | 4 | 2 | 2 | yes | 0 | 0 | yes |
| 7 | 3 | 0 | 6 | 6 | 3 | yes | 0 | 0 | yes |
| 8 | 3 | 0 | 6 | 4 | 3 | yes | 0 | 0 | yes |
| 9 | 5 | 0 | 8 | 6 | 5 | yes | 1 | 1 | yes |
| 10 | 4 | 0 | 8 | 4 | 4 | yes | 0 | 0 | yes |
| 11 | 6 | 1 | 10 | 10 | 6 | yes | 1 | 1 | yes |
| 12 | 7 | 0 | 10 | 4 | 7 | yes | 2 | 2 | yes |
| 13 | 8 | 2 | 12 | 12 | 8 | yes | 2 | 2 | yes |
| 14 | 7 | 1 | 12 | 6 | 7 | yes | 1 | 1 | yes |
| 15 | 13 | 1 | 16 | 8 | 13 | yes | 5 | 5 | yes |
| 16 | 10 | 2 | 14 | 8 | 10 | yes | 3 | 3 | yes |
| 17 | 13 | 5 | 16 | 16 | 13 | yes | 5 | 5 | yes |
| 18 | 12 | 2 | 16 | 6 | 12 | yes | 4 | 4 | yes |
| 19 | 16 | 7 | 18 | 18 | 16 | yes | 7 | 7 | yes |
| 20 | 17 | 3 | 20 | 8 | 17 | yes | 7 | 7 | yes |
| 21 | 23 | 5 | 24 | 12 | 23 | yes | 11 | 11 | yes |
| 22 | 16 | 6 | 20 | 10 | 16 | yes | 6 | 6 | yes |
| 23 | 23 | 12 | 22 | 22 | 23 | yes | 12 | 12 | yes |
| 24 | 23 | 5 | 24 | 8 | 23 | yes | 11 | 11 | yes |
| 25 | 30 | 12 | 28 | 20 | 30 | yes | 16 | 16 | yes |
| 26 | 22 | 10 | 24 | 12 | 22 | yes | 10 | 10 | yes |
| 27 | 34 | 13 | 30 | 18 | 34 | yes | 19 | 19 | yes |
| 28 | 31 | 10 | 30 | 12 | 31 | yes | 16 | 16 | yes |
| 29 | 36 | 22 | 28 | 28 | 36 | yes | 22 | 22 | yes |
| 30 | 33 | 9 | 32 | 8 | 33 | yes | 17 | 17 | yes |
| 31 | 41 | 26 | 30 | 30 | 41 | yes | 26 | 26 | yes |
| 32 | 37 | 17 | 32 | 16 | 37 | yes | 21 | 21 | yes |
| 33 | 51 | 21 | 40 | 20 | 51 | yes | 31 | 31 | yes |
| 34 | 37 | 21 | 32 | 16 | 37 | yes | 21 | 21 | yes |
| 35 | 61 | 25 | 48 | 24 | 61 | yes | 37 | 37 | yes |
| 36 | 48 | 17 | 40 | 12 | 48 | yes | 28 | 28 | yes |
| 37 | 58 | 40 | 36 | 36 | 58 | yes | 40 | 40 | yes |
| 38 | 46 | 28 | 36 | 18 | 46 | yes | 28 | 28 | yes |
| 39 | 69 | 33 | 48 | 24 | 69 | yes | 45 | 45 | yes |
| 40 | 61 | 25 | 48 | 16 | 61 | yes | 37 | 37 | yes |
| 41 | 71 | 51 | 40 | 40 | 71 | yes | 51 | 51 | yes |
| 42 | 61 | 25 | 48 | 12 | 61 | yes | 37 | 37 | yes |
| 43 | 78 | 57 | 42 | 42 | 78 | yes | 57 | 57 | yes |
| 44 | 71 | 36 | 50 | 20 | 71 | yes | 46 | 46 | yes |
| 45 | 93 | 41 | 64 | 24 | 93 | yes | 61 | 61 | yes |
| 46 | 67 | 45 | 44 | 22 | 67 | yes | 45 | 45 | yes |
| 47 | 93 | 70 | 46 | 46 | 93 | yes | 70 | 70 | yes |
| 48 | 81 | 37 | 56 | 16 | 81 | yes | 53 | 53 | yes |
| 49 | 108 | 69 | 60 | 42 | 108 | yes | 78 | 78 | yes |
| 50 | 84 | 48 | 56 | 20 | 84 | yes | 56 | 56 | yes |
| 51 | 113 | 65 | 64 | 32 | 113 | yes | 81 | 81 | yes |
| 52 | 97 | 55 | 60 | 24 | 97 | yes | 67 | 67 | yes |
| 53 | 118 | 92 | 52 | 52 | 118 | yes | 92 | 92 | yes |
| 54 | 94 | 52 | 60 | 18 | 94 | yes | 64 | 64 | yes |
| 55 | 141 | 81 | 80 | 40 | 141 | yes | 101 | 101 | yes |
| 56 | 115 | 61 | 72 | 24 | 115 | yes | 79 | 79 | yes |
| 57 | 139 | 85 | 72 | 36 | 139 | yes | 103 | 103 | yes |
| 58 | 106 | 78 | 56 | 28 | 106 | yes | 78 | 78 | yes |
| 59 | 146 | 117 | 58 | 58 | 146 | yes | 117 | 117 | yes |
| 60 | 125 | 57 | 80 | 16 | 125 | yes | 85 | 85 | yes |
| 61 | 156 | 126 | 60 | 60 | 156 | yes | 126 | 126 | yes |
| 62 | 121 | 91 | 60 | 30 | 121 | yes | 91 | 91 | yes |
| 63 | 175 | 97 | 96 | 36 | 175 | yes | 127 | 127 | yes |
| 64 | 141 | 93 | 72 | 32 | 141 | yes | 105 | 105 | yes |
| 65 | 193 | 121 | 96 | 48 | 193 | yes | 145 | 145 | yes |
| 66 | 141 | 81 | 80 | 20 | 141 | yes | 101 | 101 | yes |
| 67 | 188 | 155 | 66 | 66 | 188 | yes | 155 | 155 | yes |
| 68 | 161 | 105 | 80 | 32 | 161 | yes | 121 | 121 | yes |
| 69 | 199 | 133 | 88 | 44 | 199 | yes | 155 | 155 | yes |
| 70 | 169 | 97 | 96 | 24 | 169 | yes | 121 | 121 | yes |
| 71 | 211 | 176 | 70 | 70 | 211 | yes | 176 | 176 | yes |
| 72 | 175 | 97 | 96 | 24 | 175 | yes | 127 | 127 | yes |
| 73 | 223 | 187 | 72 | 72 | 223 | yes | 187 | 187 | yes |
| 74 | 172 | 136 | 72 | 36 | 172 | yes | 136 | 136 | yes |
| 75 | 237 | 145 | 112 | 40 | 237 | yes | 181 | 181 | yes |
| 76 | 199 | 136 | 90 | 36 | 199 | yes | 154 | 154 | yes |
| 77 | 271 | 181 | 120 | 60 | 271 | yes | 211 | 211 | yes |
| 78 | 193 | 121 | 96 | 24 | 193 | yes | 145 | 145 | yes |
| 79 | 261 | 222 | 78 | 78 | 261 | yes | 222 | 222 | yes |
| 80 | 225 | 137 | 112 | 32 | 225 | yes | 169 | 169 | yes |
| 81 | 271 | 190 | 108 | 54 | 271 | yes | 217 | 217 | yes |
| 82 | 211 | 171 | 80 | 40 | 211 | yes | 171 | 171 | yes |
| 83 | 288 | 247 | 82 | 82 | 288 | yes | 247 | 247 | yes |
| 84 | 235 | 133 | 120 | 24 | 235 | yes | 175 | 175 | yes |
| 85 | 321 | 225 | 128 | 64 | 321 | yes | 257 | 257 | yes |
| 86 | 232 | 190 | 84 | 42 | 232 | yes | 190 | 190 | yes |
| 87 | 309 | 225 | 112 | 56 | 309 | yes | 253 | 253 | yes |
| 88 | 271 | 181 | 120 | 40 | 271 | yes | 211 | 211 | yes |
| 89 | 331 | 287 | 88 | 88 | 331 | yes | 287 | 287 | yes |
| 90 | 257 | 153 | 128 | 24 | 257 | yes | 193 | 193 | yes |
| 91 | 373 | 265 | 144 | 72 | 373 | yes | 301 | 301 | yes |
| 92 | 287 | 210 | 110 | 44 | 287 | yes | 232 | 232 | yes |
| 93 | 351 | 261 | 120 | 60 | 351 | yes | 291 | 291 | yes |
| 94 | 277 | 231 | 92 | 46 | 277 | yes | 231 | 231 | yes |
| 95 | 397 | 289 | 144 | 72 | 397 | yes | 325 | 325 | yes |
| 96 | 297 | 193 | 128 | 32 | 297 | yes | 233 | 233 | yes |
| 97 | 393 | 345 | 96 | 96 | 393 | yes | 345 | 345 | yes |
| 98 | 313 | 235 | 120 | 42 | 313 | yes | 253 | 253 | yes |
| 99 | 411 | 281 | 160 | 60 | 411 | yes | 331 | 331 | yes |
| 100 | 341 | 231 | 140 | 40 | 341 | yes | 271 | 271 | yes |
| 101 | 426 | 376 | 100 | 100 | 426 | yes | 376 | 376 | yes |
| 102 | 321 | 225 | 128 | 32 | 321 | yes | 257 | 257 | yes |
| 103 | 443 | 392 | 102 | 102 | 443 | yes | 392 | 392 | yes |
| 104 | 373 | 265 | 144 | 48 | 373 | yes | 301 | 301 | yes |
| 105 | 457 | 289 | 192 | 48 | 457 | yes | 361 | 361 | yes |
| 106 | 352 | 300 | 104 | 52 | 352 | yes | 300 | 300 | yes |
| 107 | 478 | 425 | 106 | 106 | 478 | yes | 425 | 425 | yes |
| 108 | 373 | 250 | 150 | 36 | 373 | yes | 298 | 298 | yes |
| 109 | 496 | 442 | 108 | 108 | 496 | yes | 442 | 442 | yes |
| 110 | 401 | 281 | 160 | 40 | 401 | yes | 321 | 321 | yes |
| 111 | 493 | 385 | 144 | 72 | 493 | yes | 421 | 421 | yes |
| 112 | 433 | 301 | 168 | 48 | 433 | yes | 349 | 349 | yes |
| 113 | 533 | 477 | 112 | 112 | 533 | yes | 477 | 477 | yes |
| 114 | 397 | 289 | 144 | 36 | 397 | yes | 325 | 325 | yes |
| 115 | 573 | 441 | 176 | 88 | 573 | yes | 485 | 485 | yes |
| 116 | 449 | 351 | 140 | 56 | 449 | yes | 379 | 379 | yes |
| 117 | 565 | 409 | 192 | 72 | 565 | yes | 469 | 469 | yes |
| 118 | 436 | 378 | 116 | 58 | 436 | yes | 378 | 378 | yes |
| 119 | 625 | 481 | 192 | 96 | 625 | yes | 529 | 529 | yes |
| 120 | 457 | 289 | 192 | 32 | 457 | yes | 361 | 361 | yes |
| 121 | 631 | 526 | 160 | 110 | 631 | yes | 551 | 551 | yes |
| 122 | 466 | 406 | 120 | 60 | 466 | yes | 406 | 406 | yes |
| 123 | 601 | 481 | 160 | 80 | 601 | yes | 521 | 521 | yes |
| 124 | 511 | 406 | 150 | 60 | 511 | yes | 436 | 436 | yes |
| 125 | 666 | 536 | 180 | 100 | 666 | yes | 576 | 576 | yes |
| 126 | 493 | 337 | 192 | 36 | 493 | yes | 397 | 397 | yes |
| 127 | 673 | 610 | 126 | 126 | 673 | yes | 610 | 610 | yes |
| 128 | 545 | 433 | 160 | 64 | 545 | yes | 465 | 465 | yes |
| 129 | 659 | 533 | 168 | 84 | 659 | yes | 575 | 575 | yes |
| 130 | 553 | 409 | 192 | 48 | 553 | yes | 457 | 457 | yes |

B2 holds for 126 of 126 values N = 5..130; failures: none
B2q holds for 126 of 126 values; failures: none

## B_2(Z/p)/Delta for subgroups Delta <= F_p^* (the blocks of Frobenius groups C_p x| C_k, AGL(1,p), D_p)

CONJECTURE XD (numerical): let Delta' = <Delta, -1>.  rank B_2(Z/p)/Delta = g(X_{Delta'}(p)) + [ -1 not in Delta ] * (p-1)/|Delta'| ... i.e. the genus of the intermediate modular curve, plus c/2 = (p-1)/|Delta'| when -1 is not in Delta.  (Delta = {+-1}: X_1(p), the paper's D_p case; Delta = F_p^*: X_0(p).)

| p | k=|Delta| | -1 in Delta | rank B_2(Z/p)/Delta | g(X_Delta'(p)) | extra (p-1)/|Delta'| if -1 not in Delta | ok |
|---|---|---|---|---|---|---|
| 5 | 1 | no | 2 | 0 | 2 | yes |
| 5 | 2 | yes | 0 | 0 | 0 | yes |
| 5 | 4 | yes | 0 | 0 | 0 | yes |
| 7 | 1 | no | 3 | 0 | 3 | yes |
| 7 | 2 | yes | 0 | 0 | 0 | yes |
| 7 | 3 | no | 1 | 0 | 1 | yes |
| 7 | 6 | yes | 0 | 0 | 0 | yes |
| 11 | 1 | no | 6 | 1 | 5 | yes |
| 11 | 2 | yes | 1 | 1 | 0 | yes |
| 11 | 5 | no | 2 | 1 | 1 | yes |
| 11 | 10 | yes | 1 | 1 | 0 | yes |
| 13 | 1 | no | 8 | 2 | 6 | yes |
| 13 | 2 | yes | 2 | 2 | 0 | yes |
| 13 | 3 | no | 2 | 0 | 2 | yes |
| 13 | 4 | yes | 0 | 0 | 0 | yes |
| 13 | 6 | yes | 0 | 0 | 0 | yes |
| 13 | 12 | yes | 0 | 0 | 0 | yes |
| 17 | 1 | no | 13 | 5 | 8 | yes |
| 17 | 2 | yes | 5 | 5 | 0 | yes |
| 17 | 4 | yes | 1 | 1 | 0 | yes |
| 17 | 8 | yes | 1 | 1 | 0 | yes |
| 17 | 16 | yes | 1 | 1 | 0 | yes |
| 19 | 1 | no | 16 | 7 | 9 | yes |
| 19 | 2 | yes | 7 | 7 | 0 | yes |
| 19 | 3 | no | 4 | 1 | 3 | yes |
| 19 | 6 | yes | 1 | 1 | 0 | yes |
| 19 | 9 | no | 2 | 1 | 1 | yes |
| 19 | 18 | yes | 1 | 1 | 0 | yes |
| 23 | 1 | no | 23 | 12 | 11 | yes |
| 23 | 2 | yes | 12 | 12 | 0 | yes |
| 23 | 11 | no | 3 | 2 | 1 | yes |
| 23 | 22 | yes | 2 | 2 | 0 | yes |
| 29 | 1 | no | 36 | 22 | 14 | yes |
| 29 | 2 | yes | 22 | 22 | 0 | yes |
| 29 | 4 | yes | 8 | 8 | 0 | yes |
| 29 | 7 | no | 6 | 4 | 2 | yes |
| 29 | 14 | yes | 4 | 4 | 0 | yes |
| 29 | 28 | yes | 2 | 2 | 0 | yes |
| 31 | 1 | no | 41 | 26 | 15 | yes |
| 31 | 2 | yes | 26 | 26 | 0 | yes |
| 31 | 3 | no | 11 | 6 | 5 | yes |
| 31 | 5 | no | 9 | 6 | 3 | yes |
| 31 | 6 | yes | 6 | 6 | 0 | yes |
| 31 | 10 | yes | 6 | 6 | 0 | yes |
| 31 | 15 | no | 3 | 2 | 1 | yes |
| 31 | 30 | yes | 2 | 2 | 0 | yes |
| 37 | 1 | no | 58 | 40 | 18 | yes |
| 37 | 2 | yes | 40 | 40 | 0 | yes |
| 37 | 3 | no | 16 | 10 | 6 | yes |
| 37 | 4 | yes | 16 | 16 | 0 | yes |
| 37 | 6 | yes | 10 | 10 | 0 | yes |
| 37 | 9 | no | 6 | 4 | 2 | yes |
| 37 | 12 | yes | 4 | 4 | 0 | yes |
| 37 | 18 | yes | 4 | 4 | 0 | yes |
| 37 | 36 | yes | 2 | 2 | 0 | yes |
| 41 | 1 | no | 71 | 51 | 20 | yes |
| 41 | 2 | yes | 51 | 51 | 0 | yes |
| 41 | 4 | yes | 21 | 21 | 0 | yes |
| 41 | 5 | no | 15 | 11 | 4 | yes |
| 41 | 8 | yes | 11 | 11 | 0 | yes |
| 41 | 10 | yes | 11 | 11 | 0 | yes |
| 41 | 20 | yes | 5 | 5 | 0 | yes |
| 41 | 40 | yes | 3 | 3 | 0 | yes |
| 43 | 1 | no | 78 | 57 | 21 | yes |
| 43 | 2 | yes | 57 | 57 | 0 | yes |
| 43 | 3 | no | 22 | 15 | 7 | yes |
| 43 | 6 | yes | 15 | 15 | 0 | yes |
| 43 | 7 | no | 12 | 9 | 3 | yes |
| 43 | 14 | yes | 9 | 9 | 0 | yes |
| 43 | 21 | no | 4 | 3 | 1 | yes |
| 43 | 42 | yes | 3 | 3 | 0 | yes |
| 47 | 1 | no | 93 | 70 | 23 | yes |
| 47 | 2 | yes | 70 | 70 | 0 | yes |
| 47 | 23 | no | 5 | 4 | 1 | yes |
| 47 | 46 | yes | 4 | 4 | 0 | yes |
| 53 | 1 | no | 118 | 92 | 26 | yes |
| 53 | 2 | yes | 92 | 92 | 0 | yes |
| 53 | 4 | yes | 40 | 40 | 0 | yes |
| 53 | 13 | no | 10 | 8 | 2 | yes |
| 53 | 26 | yes | 8 | 8 | 0 | yes |
| 53 | 52 | yes | 4 | 4 | 0 | yes |
| 59 | 1 | no | 146 | 117 | 29 | yes |
| 59 | 2 | yes | 117 | 117 | 0 | yes |
| 59 | 29 | no | 6 | 5 | 1 | yes |
| 59 | 58 | yes | 5 | 5 | 0 | yes |
| 61 | 1 | no | 156 | 126 | 30 | yes |
| 61 | 2 | yes | 126 | 126 | 0 | yes |
| 61 | 3 | no | 46 | 36 | 10 | yes |
| 61 | 4 | yes | 56 | 56 | 0 | yes |
| 61 | 5 | no | 32 | 26 | 6 | yes |
| 61 | 6 | yes | 36 | 36 | 0 | yes |
| 61 | 10 | yes | 26 | 26 | 0 | yes |
| 61 | 12 | yes | 16 | 16 | 0 | yes |
| 61 | 15 | no | 10 | 8 | 2 | yes |
| 61 | 20 | yes | 12 | 12 | 0 | yes |
| 61 | 30 | yes | 8 | 8 | 0 | yes |
| 61 | 60 | yes | 4 | 4 | 0 | yes |

CONJECTURE XD holds in 97 of 97 cases (primes 5..61, every subgroup Delta).

## BC_2(AGL(1,p)) (not in the paper; Julia REPORT.md: 'no pattern found for BC_2 or BC_3')

Theorem 5.2: the classes [H,Y] are [C_p, C_p] (acted on by F_p^* = N_G(C_p)/C_p) and [C_d, C_e], d | e | p-1 (d > 1), N_G(C_d) = C_{p-1} acting trivially on the characters of C_d.  Hence (consequence of Thm 5.2, checked by the table):

    BC_2(AGL(1,p)) = B_2(Z/p)/F_p^*  (+)  (+)_{d | p-1, d > 1} B_2(Z/d)^{tau((p-1)/d)}  and  rank = g(X_0(p)) + sum_d tau((p-1)/d) rank B_2(Z/d)  [CONJ XD for the first term].

| p | rank BC_2(AGL(1,p)) computed | g(X_0(p)) + sum | agree |
|---|---|---|---|
| 5 | 1 | 1 | yes |
| 7 | 4 | 4 | yes |
| 11 | 9 | 9 | yes |
| 13 | 16 | 16 | yes |
| 17 | 20 | 20 | yes |
| 19 | 31 | 31 | yes |
| 23 | 30 | 30 | yes |
| 29 | 58 | 58 | yes |

## Abelian G

READ (Paper (6.1), Thm 5.2 for abelian G): BC_n(G) = (+)_{H'' <= H' <= G} B_n(H''), i.e. B_n(H'') appears s(G/H'') = #subgroups of G/H'' times.  Everything below is a consequence of this + computation.

### n = 1 (PROVED from (6.1) + B_1(H) = Z^{phi(|H|)} for H cyclic, 0 otherwise)

rank BC_1(G) = sum_{1 != g in G} #{H' <= G : <g> <= H'}.  Checked against the table for every abelian G in it:

116 abelian groups tested, mismatches: none

### G = (Z/2)^r

B_n(F_2^m) = 0 for m != n in all computed cases (m <= 4, n <= 4) and B_n(F_2^n) = (Z/2)^{2^{n(n-1)/2}} (n <= 4: the 'Steinberg' pattern of REPORT.md).  Granting this (CONJECTURE for n >= 5), (6.1) gives

    BC_n((Z/2)^r) = (Z/2)^{ 2^{n(n-1)/2} * [r choose n]_2 * S_2(r-n) },  S_2(k) = #subgroups of F_2^k = sum_j [k choose j]_2, and 0 for n > r.

| r | n | computed | formula | agree |
|---|---|---|---|---|
| 1 | 2 | 0 | (Z/2)^0 | yes |
| 1 | 3 | 0 | (Z/2)^0 | yes |
| 1 | 4 | 0 | (Z/2)^0 | yes |
| 2 | 2 | (Z/2)^2 | (Z/2)^2 | yes |
| 2 | 3 | 0 | (Z/2)^0 | yes |
| 2 | 4 | 0 | (Z/2)^0 | yes |
| 3 | 2 | (Z/2)^28 | (Z/2)^28 | yes |
| 3 | 3 | (Z/2)^8 | (Z/2)^8 | yes |
| 3 | 4 | 0 | (Z/2)^0 | yes |
| 4 | 2 | (Z/2)^350 | (Z/2)^350 | yes |
| 4 | 3 | (Z/2)^240 | (Z/2)^240 | yes |
| 4 | 4 | (Z/2)^64 | (Z/2)^64 | yes |
| 5 | 2 | (Z/2)^4960 | (Z/2)^4960 | yes |
| 5 | 3 | (Z/2)^6200 | (Z/2)^6200 | yes |
| 5 | 4 | (Z/2)^3968 | (Z/2)^3968 | yes |
| 6 | 2 | (Z/2)^87234 | (Z/2)^87234 | yes |
| 6 | 3 | (Z/2)^178560 | (Z/2)^178560 | yes |
| 6 | 4 | (Z/2)^208320 | (Z/2)^208320 | yes |

### cd and cd_Q of abelian groups of order <= 32 (lower bounds; complete data only)

| G | order | cd | cd_Q | log2|G| | log3|G|+1 |
|---|---|---|---|---|---|
| C2 | 2 | 1 | 1 | 1.00 | 1.63 |
| C3 | 3 | 2 | 2 | 1.58 | 2.00 |
| C2xC2 | 4 | 2 | 1 | 2.00 | 2.26 |
| C4 | 4 | 2 | 2 | 2.00 | 2.26 |
| C5 | 5 | 2 | 2 | 2.32 | 2.46 |
| C6 | 6 | 2 | 2 | 2.58 | 2.63 |
| C7 | 7 | 3 | 2 | 2.81 | 2.77 |
| C2xC2xC2 | 8 | 3 | 1 | 3.00 | 2.89 |
| C2xC4 | 8 | 3 | 2 | 3.00 | 2.89 |
| C8 | 8 | 3 | 2 | 3.00 | 2.89 |
| C3xC3 | 9 | 3 | 3 | 3.17 | 3.00 |
| C9 | 9 | 3 | 3 | 3.17 | 3.00 |
| C10 | 10 | 3 | 2 | 3.32 | 3.10 |
| C11 | 11 | 3 | 3 | 3.46 | 3.18 |
| C12 | 12 | 3 | 3 | 3.58 | 3.26 |
| C2xC6 | 12 | 3 | 2 | 3.58 | 3.26 |
| C13 | 13 | 3 | 3 | 3.70 | 3.33 |
| C14 | 14 | 3 | 3 | 3.81 | 3.40 |
| C15 | 15 | 3 | 3 | 3.91 | 3.46 |
| C16 | 16 | 4 | 3 | 4.00 | 3.52 |
| C2xC2xC2xC2 | 16 | 4 | 1 | 4.00 | 3.52 |
| C2xC2xC4 | 16 | 4 | 2 | 4.00 | 3.52 |
| C2xC8 | 16 | 4 | 3 | 4.00 | 3.52 |
| C4xC4 | 16 | 4 | 3 | 4.00 | 3.52 |
| C17 | 17 | 3 | 3 | 4.09 | 3.58 |
| C18 | 18 | 3 | 3 | 4.17 | 3.63 |
| C3xC6 | 18 | 3 | 3 | 4.17 | 3.63 |
| C19 | 19 | 3 | 3 | 4.25 | 3.68 |
| C20 | 20 | 4 | 3 | 4.32 | 3.73 |
| C2xC10 | 20 | 4 | 3 | 4.32 | 3.73 |
| C21 | 21 | 3 | 3 | 4.39 | 3.77 |
| C23 | 23 | 3 | 3 | 4.52 | 3.85 |

## cd and cd_Q for groups of prime-power order and for cyclic groups

`cd` = largest computed n with BC_n != 0; `?` after a number means the data are NOT complete (some larger n was not reached), so the number is only a lower bound.

| G | order | a(G) | log2 a | cd | cd_Q | log3 a + 1 | complete |
|---|---|---|---|---|---|---|---|
| C2 | 2 | 2 | 1.00 | 1 | 1 | 1.63 | yes |
| C3 | 3 | 3 | 1.58 | 2 | 2 | 2.00 | yes |
| C2xC2 | 4 | 4 | 2.00 | 2 | 1 | 2.26 | yes |
| C4 | 4 | 4 | 2.00 | 2 | 2 | 2.26 | yes |
| C5 | 5 | 5 | 2.32 | 2 | 2 | 2.46 | yes |
| C7 | 7 | 7 | 2.81 | 3 | 2 | 2.77 | yes |
| C2xC2xC2 | 8 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| C2xC4 | 8 | 8 | 3.00 | 3 | 2 | 2.89 | yes |
| C8 | 8 | 8 | 3.00 | 3 | 2 | 2.89 | yes |
| D4 | 8 | 4 | 2.00 | 2 | 1 | 2.26 | yes |
| Dic2 | 8 | 4 | 2.00 | 2 | 1 | 2.26 | yes |
| C3xC3 | 9 | 9 | 3.17 | 3 | 3 | 3.00 | yes |
| C9 | 9 | 9 | 3.17 | 3 | 3 | 3.00 | yes |
| C11 | 11 | 11 | 3.46 | 3 | 3 | 3.18 | yes |
| C13 | 13 | 13 | 3.70 | 3 | 3 | 3.33 | yes |
| C16 | 16 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| C2^2:C4 | 16 | 8 | 3.00 | 3 | 2 | 2.89 | yes |
| C2xC2xC2xC2 | 16 | 16 | 4.00 | 4 | 1 | 3.52 | yes |
| C2xC2xC4 | 16 | 16 | 4.00 | 4 | 2 | 3.52 | yes |
| C2xC8 | 16 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| C4:C4 | 16 | 8 | 3.00 | 3 | 2 | 2.89 | yes |
| C4xC4 | 16 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| D4xC2 | 16 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| D8 | 16 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| Dic4 | 16 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| M16 | 16 | 8 | 3.00 | 3 | 2 | 2.89 | yes |
| Q8xC2 | 16 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| SD16 | 16 | 8 | 3.00 | 3 | 2 | 2.89 | yes |
| C17 | 17 | 17 | 4.09 | 3 | 3 | 3.58 | yes |
| C19 | 19 | 19 | 4.25 | 3 | 3 | 3.68 | yes |
| C23 | 23 | 23 | 4.52 | 3 | 3 | 3.85 | yes |
| C25 | 25 | 25 | 4.64 | 4? | 3? | 3.93 | no (first missing n=5) |
| C5xC5 | 25 | 25 | 4.64 | 4? | 3? | 3.93 | no (first missing n=5) |
| C27 | 27 | 27 | 4.75 | 4? | 4? | 4.00 | no (first missing n=5) |
| C3xC3xC3 | 27 | 27 | 4.75 | 4? | 4? | 4.00 | no (first missing n=5) |
| C3xC9 | 27 | 27 | 4.75 | 4? | 4? | 4.00 | no (first missing n=5) |
| ES27m | 27 | 9 | 3.17 | 3 | 3 | 3.00 | yes |
| ES27p | 27 | 9 | 3.17 | 3 | 3 | 3.00 | yes |
| C29 | 29 | 29 | 4.86 | 4? | 3? | 4.07 | no (first missing n=None) |
| C31 | 31 | 31 | 4.95 | 3? | 3? | 4.13 | no (first missing n=4) |
| C2xC16 | 32 | 32 | 5.00 | 3? | 3? | 4.15 | no (first missing n=4) |
| C2xC2xC2xC2xC2 | 32 | 32 | 5.00 | 4? | 1? | 4.15 | no (first missing n=5) |
| C2xC2xC2xC4 | 32 | 32 | 5.00 | 3? | 2? | 4.15 | no (first missing n=4) |
| C2xC2xC8 | 32 | 32 | 5.00 | 4? | 3? | 4.15 | no (first missing n=5) |
| C2xC4xC4 | 32 | 32 | 5.00 | 4? | 3? | 4.15 | no (first missing n=5) |
| C32 | 32 | 32 | 5.00 | 3? | 3? | 4.15 | no (first missing n=4) |
| C4xC8 | 32 | 32 | 5.00 | 3? | 3? | 4.15 | no (first missing n=4) |
| D16 | 32 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| Dic8 | 32 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| ES32m | 32 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| ES32p | 32 | 8 | 3.00 | 3 | 1 | 2.89 | yes |
| C37 | 37 | 37 | 5.21 | 3? | 3? | 4.29 | no (first missing n=4) |
| C41 | 41 | 41 | 5.36 | 3? | 3? | 4.38 | no (first missing n=4) |
| C43 | 43 | 43 | 5.43 | 3? | 3? | 4.42 | no (first missing n=4) |
| C47 | 47 | 47 | 5.55 | 3? | 3? | 4.50 | no (first missing n=None) |
| C49 | 49 | 49 | 5.61 | 2? | 2? | 4.54 | no (first missing n=3) |
| C7xC7 | 49 | 49 | 5.61 | 3? | 3? | 4.54 | no (first missing n=None) |
| C53 | 53 | 53 | 5.73 | 2? | 2? | 4.61 | no (first missing n=3) |
| C59 | 59 | 59 | 5.88 | 2? | 2? | 4.71 | no (first missing n=3) |
| C61 | 61 | 61 | 5.93 | 2? | 2? | 4.74 | no (first missing n=3) |
| C2xC2xC16 | 64 | 64 | 6.00 | 2? | 2? | 4.79 | no (first missing n=3) |
| C2xC2xC2xC2xC2xC2 | 64 | 64 | 6.00 | 4? | 1? | 4.79 | no (first missing n=5) |
| C2xC2xC2xC2xC4 | 64 | 64 | 6.00 | 3? | 2? | 4.79 | no (first missing n=4) |
| C2xC2xC2xC8 | 64 | 64 | 6.00 | 3? | 3? | 4.79 | no (first missing n=4) |
| C2xC2xC4xC4 | 64 | 64 | 6.00 | 3? | 3? | 4.79 | no (first missing n=4) |
| C2xC32 | 64 | 64 | 6.00 | 2? | 2? | 4.79 | no (first missing n=3) |
| C2xC4xC8 | 64 | 64 | 6.00 | 3? | 3? | 4.79 | no (first missing n=None) |
| C4xC16 | 64 | 64 | 6.00 | 2? | 2? | 4.79 | no (first missing n=3) |
| C4xC4xC4 | 64 | 64 | 6.00 | 3? | 3? | 4.79 | no (first missing n=4) |
| C64 | 64 | 64 | 6.00 | 2? | 2? | 4.79 | no (first missing n=3) |
| C8xC8 | 64 | 64 | 6.00 | 2? | 2? | 4.79 | no (first missing n=3) |
| D32 | 64 | 32 | 5.00 | 3? | 3? | 4.15 | no (first missing n=4) |
| D4xD4 | 64 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| D4xQ8 | 64 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| Dic16 | 64 | 32 | 5.00 | 3? | 3? | 4.15 | no (first missing n=4) |
| Q8xQ8 | 64 | 16 | 4.00 | 4 | 3 | 3.52 | yes |
| He5 | 125 | 25 | 4.64 | 4? | 3? | 3.93 | no (first missing n=5) |
| He7 | 343 | 49 | 5.61 | 3? | 3? | 4.54 | no (first missing n=4) |

### cyclic groups C_N: where is BC_n(C_N) non-zero?

| N | BC_n != 0 for n in | free part != 0 for n in | complete |
|---|---|---|---|
| 2 | [1] | [1] | yes |
| 3 | [1, 2] | [1, 2] | yes |
| 4 | [1, 2] | [1, 2] | yes |
| 5 | [1, 2] | [1, 2] | yes |
| 6 | [1, 2] | [1, 2] | yes |
| 7 | [1, 2, 3] | [1, 2] | yes |
| 8 | [1, 2, 3] | [1, 2] | yes |
| 9 | [1, 2, 3] | [1, 2, 3] | yes |
| 10 | [1, 2, 3] | [1, 2] | yes |
| 11 | [1, 2, 3] | [1, 2, 3] | yes |
| 12 | [1, 2, 3] | [1, 2, 3] | yes |
| 13 | [1, 2, 3] | [1, 2, 3] | yes |
| 14 | [1, 2, 3] | [1, 2, 3] | yes |
| 15 | [1, 2, 3] | [1, 2, 3] | yes |
| 16 | [1, 2, 3, 4] | [1, 2, 3] | yes |
| 17 | [1, 2, 3] | [1, 2, 3] | yes |
| 18 | [1, 2, 3] | [1, 2, 3] | yes |
| 19 | [1, 2, 3] | [1, 2, 3] | yes |
| 20 | [1, 2, 3, 4] | [1, 2, 3] | yes |
| 21 | [1, 2, 3] | [1, 2, 3] | yes |
| 22 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[5] not reached |
| 23 | [1, 2, 3] | [1, 2, 3] | yes |
| 24 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[5] not reached |
| 25 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[5] not reached |
| 26 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[5] not reached |
| 27 | [1, 2, 3, 4] | [1, 2, 3, 4] | no: n=[5] not reached |
| 28 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[5] not reached |
| 29 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[] not reached |
| 30 | [1, 2, 3, 4] | [1, 2, 3] | no: n=[] not reached |
| 31 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 32 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 33 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 34 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 35 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 36 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 37 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 38 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 39 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 40 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 41 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 42 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 43 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 44 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 45 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 46 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 47 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 48 | [1, 2, 3] | [1, 2, 3] | no: n=[4] not reached |
| 49 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 50 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 51 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 52 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 53 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 54 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 55 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 56 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 57 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 58 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 59 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 60 | [1, 2, 3] | [1, 2, 3] | no: n=[] not reached |
| 61 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 62 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 63 | [1, 2] | [1, 2] | no: n=[3] not reached |
| 64 | [1, 2] | [1, 2] | no: n=[3] not reached |

## Selected values (n = 1..5; `?` = not reached by the pure-Python code, NOT zero)

| G | order | BC_1 | BC_2 | BC_3 | BC_4 | BC_5 | source of the check |
|---|---|---|---|---|---|---|---|
| C3 | 3 | Z^2 | Z | 0 | 0 |  | paper (n=2) |
| C4 | 4 | Z^4 | Z | 0 | 0 |  | none (new) |
| C5 | 5 | Z^4 | Z^2 | 0 | 0 |  | none (new) |
| C6 | 6 | Z^8 | Z/2 x Z^4 | 0 | 0 |  | none (new) |
| C7 | 7 | Z^6 | Z/2 x Z^3 | Z/2 | 0 | 0 | none (new) |
| C8 | 8 | Z^11 | Z/4 x Z^5 | Z/2 | 0 | 0 | none (new) |
| C9 | 9 | Z^10 | Z/3 x Z^7 | Z | 0 | 0 | none (new) |
| C10 | 10 | Z^14 | (Z/2)^3 x Z/3 x Z^8 | (Z/2)^2 | 0 | 0 | none (new) |
| C12 | 12 | Z^22 | (Z/2)^2 x Z/8 x Z^16 | (Z/2)^2 x Z^2 | 0 | 0 | none (new) |
| C15 | 15 | Z^20 | Z/8 x Z^19 | Z/2 x Z^5 | 0 | 0 | none (new) |
| C16 | 16 | Z^26 | (Z/2)^2 x (Z/4)^2 x Z/16 x Z^19 | (Z/2)^7 x Z^3 | Z/2 | 0 | none (new) |
| C20 | 20 | Z^36 | (Z/2)^8 x Z/8 x (Z/3)^3 x Z^33 | (Z/2)^13 x Z^7 | (Z/2)^3 | 0 | none (new) |
| C24 | 24 | Z^52 | (Z/2)^5 x (Z/4)^2 x (Z/8)^2 x Z/32 x Z^57 | (Z/2)^16 x Z/4 x Z^17 | (Z/2)^5 | ? | none (new) |
| C25 | 25 | Z^28 | Z/25 x Z^34 | (Z/2)^3 x Z^16 | Z/2 | ? | none (new) |
| C27 | 27 | Z^36 | (Z/3)^2 x Z/27 x Z^47 | (Z/2)^2 x Z/3 x Z^23 | Z | ? | none (new) |
| C2xC2 | 4 | Z^6 | (Z/2)^2 | 0 | 0 |  | audit |
| C2xC4 | 8 | Z^19 | (Z/2)^7 x Z^6 | (Z/2)^3 | 0 | 0 | audit |
| C2xC2xC2 | 8 | Z^35 | (Z/2)^28 | (Z/2)^8 | 0 | 0 | audit |
| C3xC3 | 9 | Z^16 | Z^15 | Z^3 | 0 | 0 | audit+REPORT.md |
| C2xC6 | 12 | Z^34 | (Z/2)^14 x Z/4 x Z^20 | (Z/2)^9 | 0 | 0 | none (new) |
| C3xC9 | 27 | Z^66 | (Z/3)^6 x Z/9 x Z^96 | (Z/2)^6 x (Z/3)^3 x Z^42 | Z^5 | ? | none (new) |
| C4xC4 | 16 | Z^60 | (Z/2)^29 x Z^41 | (Z/2)^31 x Z^5 | (Z/2)^7 | 0 | none (new) |
| C2xC2xC4 | 16 | Z^104 | (Z/2)^90 x Z^44 | (Z/2)^77 | (Z/2)^17 | 0 | none (new) |
| C2xC8 | 16 | Z^48 | (Z/2)^18 x (Z/4)^4 x Z/8 x Z^30 | (Z/2)^24 x Z | (Z/2)^4 | 0 | none (new) |
| C5xC5 | 25 | Z^48 | (Z/5)^2 x Z^70 | (Z/2)^18 x Z^22 | (Z/2)^6 | ? | none (new) |
| C2xC2xC2xC2 | 16 | Z^240 | (Z/2)^350 | (Z/2)^240 | (Z/2)^64 | 0 | none (new) |
| C3xC3xC3 | 27 | Z^156 | Z^260 | Z^144 | Z^27 | ? | none (new) |
| S3 | 6 | Z^2 | Z/2 | 0 | 0 |  | paper+Julia |
| D4 | 8 | Z^10 | (Z/2)^3 | 0 | 0 |  | paper+Julia |
| Dic2 | 8 | Z^8 | (Z/2)^3 | 0 | 0 |  | audit (Q8) |
| Dic3 | 12 | Z^9 | (Z/2)^3 x Z/4 x Z | 0 | 0 |  | audit |
| D5 | 10 | Z^3 | (Z/2)^2 | 0 | 0 |  | paper+Julia |
| D6 | 12 | Z^11 | (Z/2)^5 x Z/4 | 0 | 0 |  | paper+Julia |
| D7 | 14 | Z^4 | (Z/2)^2 x Z/4 | Z/2 | 0 | 0 | paper+Julia |
| D8 | 16 | Z^16 | (Z/2)^6 x Z/8 | Z/2 | 0 | 0 | audit |
| Dic4 | 16 | Z^14 | (Z/2)^6 x Z/8 | Z/2 | 0 | 0 | audit (Q16) |
| SD16 | 16 | Z^15 | (Z/2)^4 x Z/8 x Z | Z/2 | 0 | 0 | audit |
| M16 | 16 | Z^27 | (Z/2)^8 x Z^10 | (Z/2)^4 | 0 | 0 | audit |
| A4 | 12 | Z^4 | Z | 0 | 0 |  | audit |
| S4 | 24 | Z^9 | (Z/2)^3 | 0 | 0 |  | paper+Julia |
| A5 | 60 | Z^5 | (Z/2)^3 | 0 | 0 |  | paper+Julia |
| S5 | 120 | Z^14 | (Z/2)^6 x Z/4 | 0 | 0 |  | paper+Julia |
| SL23 | 24 | Z^12 | (Z/2)^2 x Z^4 | 0 | 0 |  | audit (n=2,3) |
| AGL1_5 | 20 | Z^5 | Z/2 x Z | 0 | 0 |  | none (new) |
| AGL1_7 | 42 | Z^9 | Z/2 x Z/4 x Z^4 | Z/2 | 0 | 0 | none (new) |
| F7_3 | 21 | Z^4 | Z/2 x Z^2 | Z/2 | 0 | 0 | none (new) |
| F13_3 | 39 | Z^6 | Z/3 x Z/7 x Z^3 | Z/3 x Z/7 | 0 | 0 | none (new) |
| ES27p | 27 | Z^28 | Z^26 | Z^4 | 0 | 0 | paper+Julia (n=2,3; = He3) |
| ES27m | 27 | Z^22 | Z^20 | Z^4 | 0 | 0 | none (new) |
| ES32p | 32 | Z^169 | (Z/2)^117 | (Z/2)^30 | 0 | 0 | none (new) |
| ES32m | 32 | Z^147 | (Z/2)^105 | (Z/2)^30 | 0 | 0 | none (new) |
| He5 | 125 | Z^80 | Z^124 | (Z/2)^36 x Z^36 | (Z/2)^12 | ? | paper+Julia (n=2,3) |
| A6 | 360 | Z^12 | (Z/2)^7 x Z/4 x Z | Z/2 x Z | 0 | 0 | paper+Julia |
| S6 | 720 | Z^53 | (Z/2)^31 x (Z/4)^3 x Z/8 | (Z/2)^5 x Z/4 | 0 | 0 | paper+Julia |
| PSL27 | 168 | Z^9 | (Z/2)^3 x Z | Z/2 | 0 | 0 | paper+Julia |
| PSL28 | 504 | Z^13 | (Z/2)^11 x Z/4 x Z/3 x Z | (Z/2)^3 x Z | 0 | 0 | notes |
| ASL23 | 216 | Z^26 | (Z/2)^7 x Z^13 | Z/2 x Z | 0 | 0 | paper+Julia |
| S3xS3 | 36 | Z^22 | (Z/2)^14 x (Z/4)^3 x Z | Z/2 x Z | 0 | 0 | none (new) |
