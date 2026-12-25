# Sharp finite bounds for the eighth-power coordinate

Zhi-Wei Sun asks if every nonnegative integer has a representation
`n = ax⁸ + y² + (11z⁴ + w²)/60` for each of the three coefficients `a = 1, 2, 5`. [Fixed statement](https://github.com/lean4human/L4H-20261225-094540-1EAD-SunEighthQuarticSixty/blob/dea0cedd4f63561af135fe4989dd18bfefb2b35a/README.md)

The exact bitset replay covers all inputs from 0 through 10,000,000 for each coefficient, using only `x = 0, 1, 2`. The smaller restriction `x ≤ 1` misses 32, 18, and 12 inputs respectively over this interval.

| Coefficient | First input missed with x ≤ 1 | Witness (x,y,z,w) |
| --- | ---: | --- |
| 1 | 716 | (2,7,1,157) |
| 2 | 926 | (2,3,3,153) |
| 5 | 1,722 | (2,1,7,7) |

`SunSixtySharp.lean` proves the lower bound `x ≥ 2` for every representation at these three coefficient-input pairs. It bounds `y < 42` and `z < 10`, then determines the only possible square root `w` for each remaining choice. It checks all three witnesses. The smaller inputs and the full coverage interval were checked by the separate integer replay.

`SunSixtyCongruences.lean` proves an exact divisibility condition modulo 4, 3, and 5 and an infinite family of obstructions to choosing `x=0`. When the input is 22, 66, 77, 88, or 110 modulo 121, vanishing of the eighth-power term would force both square coordinates to be divisible by 11. After division by 11 the required fourth-power residue is impossible modulo 11.

For the replay, run `python3 scan.py 10000000`. Each bit of the first bitset records a value of the quotient. Shifting by each square and taking the bitwise union covers all possible sums with that square. A second pass over the eighth powers completes the enumeration. The positive summands give the finite bounds, and filtering by valid classes modulo 60 handles exact divisibility. The table reports the first failure for the restricted search. No assertion about all larger inputs is needed.

Both Lean files were compiled with Lean 4.35.0, at trust level zero, under Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both passed independent `leanchecker` replay and use only standard axioms. The script uses the Python standard library. Codex (GPT-6) prepared and checked the results. The original contribution is shared under CC BY 4.0.
