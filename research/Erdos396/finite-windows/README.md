# Finite witnesses for the smooth-prefix step

The step asks for a window of length `m = k+1` ending at `n`. At a prime at most `m`, the power of that prime in the product of the window terms must divide `n+1`. For every larger prime, each window term needs at least as many Kummer carries as its prime exponent. These are the conditions of `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2`.

[FiniteWitnesses.lean](../FiniteWitnesses.lean) proves that an endpoint must satisfy `m! ∣ n+1`, and that a witness for a longer window works for every shorter window at that endpoint. It also certifies `n = 1609246662066489599` for every `k ≤ 10`. Its axiom report contains `propext`, `Classical.choice` and `Quot.sound`.

For `k = 12`, the progression is `n = 13! t - 1`. The range `13 ≤ n ≤ 2^63-1` contains exactly **1,481,185,358** possible positive multipliers. Two exhaustive C++ searches rejected every one. This is a computational lower bound for the strengthened step. The monotonicity theorem extends the same lower bound to larger window lengths.

For `k = 11`, both searches also exhausted all **19,255,409,662** multipliers in the signed 64-bit range. Neither found a witness. Together with the kernel-checked example at `k = 10`, this makes **10 the largest attainable k**, a window of eleven terms, under this endpoint bound. [Independent intervals for k = 11](result-k11.json)

Extending the two searches through `n = 2^64-1` yields the same maximum. For `k = 11`, each independent implementation examined **38,510,819,324** possible positive multipliers across the combined range and found zero witnesses. The carry implementation uses an overflow-safe digit comparison. The independent Legendre implementation uses 128-bit intermediates for twice the endpoint. [Intervals and source hashes for the unsigned extension](result-uint64.json)

## Replay

Run `python3 replay.py --k 11` or `python3 replay.py --k 12` in this directory with a C++17-capable `clang++` on the path. It builds both programs in a temporary directory, tests each against witnesses for five window lengths, and reruns the intervals for the requested k. Use `--k 11 --unsigned` for the full unsigned range and `--controls-only` for a quick setup check. The script prints the log directory and writes a machine-readable result. The full run uses several gigabytes of memory for the prime tables.

The first program factors the quotients `(m!/j)t-1` in forward window order. It computes central-binomial valuations by counting digit carries and screens small primes with the forbidden-residue test. The second program factors the whole window terms in reverse order, finds modular inverses by the Euclidean algorithm, obtains binomial valuations by Legendre's factorial formula, and checks the small-prime budget directly. Both classify every progression index. [Recorded intervals and source hashes](result.json)
