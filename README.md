# A lower bound for the number of connected graphs determined by their adjacency spectrum

**Authors** · Quanyu Tang and Wei Wang

A finite simple undirected graph is **determined by its adjacency spectrum** (DS)
if every graph with the same adjacency characteristic polynomial is isomorphic
to it. The competing graph may be disconnected.

Let $D_N^{\mathrm{con}}$ be the number of isomorphism classes of connected DS
graphs on $N$ vertices. Each class counts once. There is a positive absolute
constant $C$ such that, for all sufficiently large integers $N$,

$$
D_N^{\mathrm{con}} \geq 2^{\binom{N}{2} - C N^2 / \sqrt{\log N}}.
$$

Here $\log$ is the natural logarithm.

## Lean formalization

Codex formalized the authors’ original informal proof in Lean 4 with Mathlib.
The theorem [`ConnectedDS.main`](Solution.lean) proves the full bound
unconditionally. A single constant works for every sufficiently large order.
The [Palomar](https://submit.palomar-registry.org/) comparison configuration
selects this theorem as its only target.

[Challenge.lean](Challenge.lean) gives the definitions and the statement
independently of the proof. [Scope.lean](ConnectedDS/Scope.lean) verifies
that testing graphs on the same vertex set covers all finite competitors
and that the quotient count equals the number of distinct spectra realized
by connected DS graphs.

The [proof guide](Proof.md) traces the argument from the construction of
marked graphs to the final count. [Verification](Verification.md) describes
the build and the comparison with the challenge.
