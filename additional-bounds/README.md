# Three proposed bounds in PG(2,16)

How many distinct points can you choose in the projective plane over GF(16) if each line contains at most r of them? Write this maximum as mᵣ. These notes concern three values of r.

| r | Claim in the notes | What can be checked directly |
|---|---|---|
| 9 | m₉ = 129. [Proposed upper bound](seven.md). | The [129-point witness](witness129/points.txt) gives the known lower bound. |
| 13 | m₁₃ = 195. Read the [pencil argument](hand-proof.md), then [the exclusion at 77](size77.md). | The [195-point witness](witness195/points.txt) gives the known lower bound. |
| 14 | m₁₄ ≤ 212. Read those same two notes, then [the exclusion at 60](size60.md). | The integer certificate checks the last counting step, not the reduction to it. No matching construction is claimed. |

The upper bounds are proof candidates pending independent mathematical review. None of these three statements is Lean-verified. Both coordinate checks are exhaustive for the given sets; neither checks optimality. For the earlier bounds and the polynomial method see [Ball's tables](https://web.mat.upc.edu/simeon.michael.ball/codebounds.html) and [On the size of a triple blocking set in PG(2,q)](https://web.mat.upc.edu/simeon.michael.ball/triple.pdf). No priority claim is made here.

## Check the finite parts

From this directory, with standard Python 3 and assertions enabled:

```sh
python -I witness129/check.py
python -I witness195/check.py
python -I verify60.py
```

The field is GF(2)[x]/(x⁴+x+1); each field element is written as the integer with the same four polynomial coefficients in binary. The 129-point script counts lines from point pairs. The 195-point script checks all 273 lines directly. The certificate for r = 14 enumerates the local patterns allowed by the proof and compares them with the global counts.
