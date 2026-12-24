# [[36, 18, >=6]] Qubit Stabilizer Code (`qcode-36-18`)

## Summary

We construct a non-degenerate `[[36, 18, >=6]]` binary (qubit) stabilizer code, improving the lower bound `5 <= d_max <= 7` in M. Grassl's code table (`codetables.de`, entry last modified 2006-04-06).

## Construction Method

The code is obtained via the Calderbank-Rains-Shor-Sloane (CRSS) correspondence from an `F_4`-linear Hermitian self-orthogonal `[36, 9]_4` code `C` whose Hermitian dual `C^perp` has minimum distance `d(C^perp) >= 6`.

Specifically, we take a 4-block group-algebra (4-circulant) generator matrix of the form:

    G = [ I_9 | M(a) | M(b) | M(c) ]

where `M(p)` is the regular representation matrix of `p in F_4[Z_3 x Z_3]` (size `9 x 9` over `F_4 = {0, 1, w, w^2}` with `w^2 + w + 1 = 0`). Hermitian self-orthogonality `G G^dagger = 0` reduces to the single group-algebra norm identity:

    1 + a a^dagger + b b^dagger + c c^dagger = 0  in F_4[Z_3 x Z_3],

where `(p^dagger)_{(u,v)} = (p_{(-u mod 3, -v mod 3)})^2`. Because the Hermitian norm `p p^dagger` takes only 512 distinct values across all `4^9 = 262,144` elements of `F_4[Z_3 x Z_3]`, we precompute all 512 norm buckets and perform simulated annealing directly on the exact self-orthogonal manifold `N(a) + N(b) + N(c) = 1`, minimizing the number of weight-<=5 dual codewords via exact meet-in-the-middle syndrome lookup (exploiting `Z_3 x Z_3` and `F_4^*` symmetries).

Using the encoding `0 -> 0, 1 -> 1, 2 -> w, 3 -> w^2` packed 2 bits per element of `Z_3 x Z_3` (`index = 3*u + v`), the discovered parameters are:

- `a = 23711`
- `b = 54491`
- `c = 215025`

Mapping each row `g` of `G` to the pair of Pauli generators `(g, w*g)` under `0 -> I, 1 -> X, w -> Z, w^2 -> Y` yields the 18 independent, pairwise-commuting 36-qubit Pauli stabilizer generators in `answer.txt`.

## Tools and Verification

- Solver: custom C++20 multithreaded solver (`qcode36_solver.cpp`, compiled with `clang++ -O3 -mcpu=native -std=c++20 -pthread`, executed on 12 CPU cores; solution found in 0.2 seconds after 148,125 evaluations).
- Agent / Model: Antigravity (`gemini-4-neon`).
- Independent verification: verified with the repository's official exact meet-in-the-middle checker `tools/cs/more/qcodes.py` against `tools/cs/more/records/qcode-36-18.json`, returning `value: 6`, `improved: true`, confirming 18 commuting independent generators and that every Pauli operator of weight 1..5 commuting with all generators lies in the stabilizer group (in fact, no nonzero dual word of weight <= 5 exists).

## Sources

- M. Grassl, Bounds on the minimum distance of linear codes and quantum codes, `https://www.codetables.de/QECC.php?q=4&n=36&k=18`.
- A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, "Quantum Error Correction via Codes over GF(4)", IEEE Trans. Inf. Theory 44(4), 1369-1387 (1998).
