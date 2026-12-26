# Guide to the proof

The central problem is to preserve enough information about a graph to
identify it from one polynomial. The proof first works with graphs carrying
an ordered family of vertex sets, called marks. It then attaches a graph
whose spectrum makes the necessary information recoverable. The marks are
auxiliary data. The final theorem counts ordinary graphs.

## 1. What the theorem counts

On [page 1 of the paper](https://hexagonmath.org/pdf/2612.08567v1#page=1),
$D_N$ counts all unlabelled simple undirected graphs on $N$ vertices
that are determined by their adjacency spectrum (DS).
Both the graph and any cospectral competitor may be disconnected.
[Definitions](ConnectedDS/Definitions.lean) uses `Fin N` to label the
vertices. The relation `isoSetoid` identifies isomorphic DS graphs, so
`count N` counts each isomorphism class once.

[Scope](ConnectedDS/Scope.lean) verifies three points about this definition.

- `adjPoly_eq_iff_eigenvalues_eq` relates equality of the integer adjacency
  characteristic polynomials to equality of the eigenvalues with multiplicity.
- `isDS_iff_all_finite` covers competitors on arbitrary finite vertex sets.
  The degree of the characteristic polynomial gives the number of vertices,
  so every competitor can be relabelled on `Fin N`.
- `count_eq_spectra` identifies $D_N$ with the number of distinct spectra
  attained by DS graphs of order $N$.

## 2. Construct a large family of inputs

A mark gives an indicator vector. Applying powers of the adjacency
matrix produces the corresponding walk vectors. When these vectors
generate the integer lattice, their pairwise inner products determine
the marked graph up to an isomorphism preserving the marks.
[Gram](ConnectedDS/Gram.lean) and [MarkedGraph](ConnectedDS/MarkedGraph.lean)
prove this identification step.

[InputTheorem](ConnectedDS/InputTheorem.lean) constructs two finite
families. The smaller family supplies many distinct marked inputs with
the generation property and quantitative spectral control. The larger
family supplies representatives for possible competitors. Bounding the
ratio of their sizes makes it possible to discard ambiguous outcomes later.
The proof uses [integer bordering](ConnectedDS/UnitExtension.lean),
[finite-field tests](ConnectedDS/StrongColumns.lean), and
[orbit counts](ConnectedDS/OrbitReps.lean).

## 3. Encode two lists and recover the attachment

The attachment implements substitutions in the determinant formula for
joining marked graphs. [Apparatus](ConnectedDS/Apparatus.lean) assembles
path and quaternion components. [ReadLists](ConnectedDS/ReadLists.lean)
uses root multiplicities to recover the lists. This part also has to
work when two candidate inputs differ.

The remaining issue is recognizing the attachment inside an arbitrary
cospectral graph. Groups of cliques of carefully chosen sizes locate
the attachment points. [Forcing](ConnectedDS/Forcing.lean) identifies the
cliques. [RecoverPorts](ConnectedDS/RecoverPorts.lean) extracts walk moments
at their attachment points. [UnpackReader](ConnectedDS/UnpackReader.lean)
then removes the short paths. [Reassemble](ConnectedDS/Reassemble.lean)
and [TrialSetup](ConnectedDS/TrialSetup.lean) reduce the competitor to
a member of the large comparison family with the same attachment.

## 4. Select one attachment and count survivors

The substitution need not separate every possible pair of inputs. The
argument bounds the expected loss in the number of distinct coefficient
lists, summing over the possible common parts of the determinant before
choosing an attachment. The order matters because the common part can
depend on all the sampled lists. A fibre of size $j \geq 2$ contributes
$j-1$ to the loss. The number of lists in all such fibres is therefore at
most twice the loss. [ChooseAttachment](ConnectedDS/ChooseAttachment.lean)
applies this estimate to the selected outcome.

For a surviving input, any cospectral graph first yields a comparison
input with the same attachment. Cancellation now gives the same evaluated
determinant, hence the same coefficient list and a marked isomorphism.
Every component of a generating input meets a mark, since otherwise all
walk vectors would vanish on that component. This also gives connectivity
after joining. [Stage](ConnectedDS/Stage.lean) proves that at least half of
the generating inputs survive, with pairwise distinct spectra.

[Dimensions](ConnectedDS/Dimensions.lean) fits the inputs and the attachment
into exactly the requested number of vertices. [RunMachine](ConnectedDS/RunMachine.lean)
combines the recognition and size estimates. [Existence](ConnectedDS/Existence.lean)
chooses all parameters and applies the counting argument for every
sufficiently large order.

To see the size of the error term, let $q=n-r$ be the effective input size
used in [TrialEstimate](ConnectedDS/TrialEstimate.lean). The construction
gives at least $2^{\binom{q}{2}}$ generating inputs and bounds $N-q$ by
$uN/\sqrt{\log N}$ for a fixed positive $u$. The loss in the exponent is
at most

$$
\binom{N}{2}-\binom{q}{2}+1
= \frac{(N-q)(N+q-1)}{2}+1
\leq \frac{uN^2}{\sqrt{\log N}}+1.
$$

[Reduction](ConnectedDS/Reduction.lean) absorbs the last unit into the
absolute constant. The abstract estimates allow a further loss in the
input count. The final application sets its coefficient to zero.

## 5. Pass from the constructed graphs to the main theorem

The construction gives connected graphs, as explained below
[Figure 7 on p. 35][fig:assembly]. Write $D_N^{\mathrm{con}}$
for the number of connected DS classes on $N$ vertices. In Lean,
`Scheme.lower` gives an exponential lower bound for this number,
`connectedCount N`. Distinct connected DS classes stay distinct among
all DS graphs because both counts use the same graph isomorphisms.
[Counting](ConnectedDS/Counting.lean) proves this inclusion as
`connectedCount_le_count`. Thus for one absolute constant $C>0$ and
every sufficiently large $N$,

$$
0 < 2^{\binom{N}{2}-C N^2/\sqrt{\log N}}
\leq D_N^{\mathrm{con}} \leq D_N.
$$

The strict positivity justifies taking the base-two logarithm. This gives
[Theorem 1][thm:count], formalized as
[`ConnectedDS.main`](Solution.lean).

$$
\log_2 D_N \geq \binom{N}{2}-C\frac{N^2}{\sqrt{\log N}}.
$$

Lean uses `Real.logb 2` on the left and the natural logarithm `Real.log`
under the square root. The same constant works for all sufficiently large
natural numbers, as expressed by the filter `atTop`.

## Correspondence with the paper

The links below use the numbering in Quanyu Tang and Wei Wang's
[Hexagon preprint 2612.08567v1](https://hexagonmath.org/2612.08567v1).
The [TeX source](https://hexagonmath.org/src/2612.08567v1/files) labels
Theorem 1 as `thm:count`. The Lean development uses
Mathlib's proofs of the real spectral theorem and Dirichlet's theorem on
primes in arithmetic progressions. See [SpectralRank](ConnectedDS/SpectralRank.lean) and
[FormExists](ConnectedDS/FormExists.lean).

The table matches proof ideas to Lean declarations. Intermediate
estimates can differ. For example, the [proof on p. 6][prop:core]
deduces a surviving fraction of $1-o(1)$ from Propositions 2.2 and 2.3.
Lean proves that at least half survive, which costs at most
one bit in the final bound. Neither the statement nor the proof of
`ConnectedDS.main` gives a practical threshold for $N$.

| Paper | Mathematical step | Related Lean declarations |
| --- | --- | --- |
| [Lemma 2.1][lem:gram] | Recover a generating marked graph from walk moments | [`iso_of_moments`](ConnectedDS/MarkedGraph.lean) |
| [Eq. (2.5)][eq:poly], [Lemma 2.4][lem:coeff] | Identify a generating input from the determinant coefficients | [`code` and `identify_code`](ConnectedDS/CoefficientLists.lean) |
| [Lemma 3.4][lem:completion] | Complete a symmetric integer matrix | [`unit_extension`](ConnectedDS/UnitExtension.lean) |
| [§4][sec:walks], [Prop. 2.2][prop:core] | Count marked types and construct the two families | [`core_reps`](ConnectedDS/OrbitReps.lean), [`Window.families`](ConnectedDS/InputTheorem.lean) |
| [Lemma 5.1][lem:sep] | Bound collisions under a rational substitution | [`separation`](ConnectedDS/Separation.lean), [`pole_step`](ConnectedDS/Substitution.lean) |
| [Lemma 6.1][lem:read] | Recover short walk counts and the marked base | [`equal_moments`](ConnectedDS/Calibration.lean), [`unpacks`](ConnectedDS/UnpackReader.lean) |
| [Lemma 7.1][lem:cells] | Recognize the graph encoding the signed matrices | [`recognition`](ConnectedDS/CellRecognition.lean) |
| [§§8.1–8.4][sec:assembly] | Realize the substitutions and fit the prescribed order | [`engine_encodes`](ConnectedDS/Apparatus.lean), [`allocate`](ConnectedDS/Dimensions.lean) |
| [Lemma 8.1][lem:words] | Recover the same attachment in a cospectral graph | [`read_lists`](ConnectedDS/ReadLists.lean), [`Prepared.recover`](ConnectedDS/TrialSetup.lean) |
| [§8.6](https://hexagonmath.org/pdf/2612.08567v1#page=37), [Prop. 2.3][prop:encode] | Apply successive substitutions and choose one attachment | [`iteration`](ConnectedDS/Iteration.lean), [`choose_attachment`](ConnectedDS/ChooseAttachment.lean) |
| [Eq. (2.4)][eq:join], [Prop. 2.3][prop:encode] | Show that the surviving inputs give DS graphs with distinct spectra | [`cancel_code`](ConnectedDS/CoefficientLists.lean), [`survivors`](ConnectedDS/Stage.lean) |
| [Theorem 1][thm:count] | Deduce the logarithmic bound for all unlabelled DS graphs | [`Scheme.lower`](ConnectedDS/Existence.lean), [`connectedCount_le_count`](ConnectedDS/Counting.lean), [`ConnectedDS.main`](Solution.lean) |

[fig:assembly]: https://hexagonmath.org/pdf/2612.08567v1#page=35
[lem:gram]: https://hexagonmath.org/pdf/2612.08567v1#page=5
[eq:poly]: https://hexagonmath.org/pdf/2612.08567v1#page=6
[lem:coeff]: https://hexagonmath.org/pdf/2612.08567v1#page=6
[lem:completion]: https://hexagonmath.org/pdf/2612.08567v1#page=10
[sec:walks]: https://hexagonmath.org/pdf/2612.08567v1#page=12
[prop:core]: https://hexagonmath.org/pdf/2612.08567v1#page=6
[lem:sep]: https://hexagonmath.org/pdf/2612.08567v1#page=17
[lem:read]: https://hexagonmath.org/pdf/2612.08567v1#page=19
[lem:cells]: https://hexagonmath.org/pdf/2612.08567v1#page=27
[sec:assembly]: https://hexagonmath.org/pdf/2612.08567v1#page=31
[lem:words]: https://hexagonmath.org/pdf/2612.08567v1#page=35
[prop:encode]: https://hexagonmath.org/pdf/2612.08567v1#page=6
[eq:join]: https://hexagonmath.org/pdf/2612.08567v1#page=6
[thm:count]: https://hexagonmath.org/pdf/2612.08567v1#page=2
