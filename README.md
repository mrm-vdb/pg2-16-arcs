# A maximum (146,10)-arc in PG(2,16)

In PG(2,16), 146 is the most points you can choose with at most ten on each line. The proof checks an explicit set of 146 points and rules out a set of 147. Points are distinct; repeated columns are not covered.

The [short proof](proof.md) gives the upper bound. The [point list](arc146_spec_points.txt) gives the lower bound. On this set, 10 lines contain two points, 42 contain six and 221 contain ten. The construction predates the upper-bound proof. For background on the notation and bounds, see [Simeon Ball's tables](https://web.mat.upc.edu/simeon.michael.ball/codebounds.html).

## Check it

Use Python 3 and Lean 4.37.0. With Lean on your PATH, run from this directory:

```sh
python -I source_audit.py
python -I recheck.py
```

The Python audit checks the point list, field arithmetic and all 273 line intersections. The second command recompiles the 19 Lean modules in a temporary directory, without Mathlib. The final statement is [Model16.maximum_146](Maximum.lean). The build checks that its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

Coordinates use the field GF(2)[x]/(x⁴+x+1): the four bits of each label are the coefficients in increasing order of degree. Each projective point is normalised so that its first nonzero coordinate is 1.

## Other bounds (proof drafts)

[Three further bounds](additional-bounds/README.md) for line caps 9, 13 and 14 are included as separate proof candidates. The 146-point Lean theorem does not verify their upper bounds; the coordinate checks concern the given constructions only.
