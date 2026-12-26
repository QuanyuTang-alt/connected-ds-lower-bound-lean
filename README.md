# Logarithmic asymptotics for the number of graphs determined by their spectrum

**Authors** · Quanyu Tang and Wei Wang

[Hexagon preprint 2612.08567v1](https://hexagonmath.org/2612.08567v1) · [PDF](https://hexagonmath.org/pdf/2612.08567v1) · [TeX source](https://hexagonmath.org/src/2612.08567v1/files) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.08567v1)

This repository formalizes [Theorem 1 (p. 2)](https://hexagonmath.org/pdf/2612.08567v1#page=2)
in Lean 4 with Mathlib. [Section 1.4 of the paper](https://hexagonmath.org/pdf/2612.08567v1#page=4)
links to [the proof at commit `ccf2def`](https://github.com/QuanyuTang-alt/connected-ds-lower-bound-lean/blob/ccf2def05893596a6c68e85e6a819b40f9d79b9b/Solution.lean).

## Theorem 1

A finite simple undirected graph is **determined by its adjacency spectrum** (DS)
if every graph with the same multiset of adjacency eigenvalues is isomorphic
to it. Let $D_N$ count the isomorphism classes of all DS graphs on $N$
vertices. Both the graph and its competitors may be disconnected.

There is an absolute constant $C > 0$ such that, for all sufficiently
large integers $N$,

$$
\log_2 D_N \geq \binom{N}{2} - C\frac{N^2}{\sqrt{\log N}}.
$$

Here $\log$ under the square root is the natural logarithm.

## Lean formalization

[`ConnectedDS.main`](Solution.lean) proves this bound.
[Challenge.lean](Challenge.lean) states it independently of
the proof and defines `count N` as the number of unlabelled DS graphs.
The [Palomar](https://submit.palomar-registry.org/) comparison configuration
selects this theorem as its only target.

The construction gives a stronger intermediate result.
[`Scheme.lower`](ConnectedDS/Existence.lean) bounds the number of connected
DS classes from below by $2^{\binom{N}{2} - C N^2 / \sqrt{\log N}}$.
[`connectedCount_le_count`](ConnectedDS/Counting.lean) proves that these
classes inject into all DS classes. Taking the base-two logarithm gives
the main theorem with the same constant. The project retains its original
`ConnectedDS` namespace.

[Scope.lean](ConnectedDS/Scope.lean) verifies that equality of the integer
adjacency characteristic polynomials is equivalent to equality of the
eigenvalues with multiplicities, that testing graphs on the same vertex set
covers all finite competitors, and that each DS spectrum contributes exactly
one class to $D_N$.

The [proof guide](Proof.md#correspondence-with-the-paper) maps the numbered
results in the paper to Lean declarations. [Verification](Verification.md)
describes the build and the comparison with the challenge.
