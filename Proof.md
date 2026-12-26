# Guide to the proof

The central problem is to preserve enough information about a graph to
identify it from one polynomial. The proof first works with graphs carrying
an ordered family of vertex sets, called marks. It then attaches a graph
whose spectrum makes the necessary information recoverable. The marks are
auxiliary data. The final theorem counts ordinary graphs.

## 1. What the theorem counts

[Definitions](ConnectedDS/Definitions.lean) uses the characteristic
polynomial of the integer adjacency matrix. This is the manuscript's
cospectrality test. The polynomial has degree equal to the number of
vertices, so a cospectral graph admits a labelling on the same finite
vertex type. The labelling starts at zero in Lean.

[Scope](ConnectedDS/Scope.lean) proves the relabelling equivalence and
identifies the quotient count with a count of distinct spectra.
[Counting](ConnectedDS/Counting.lean) supplies the lower bound used in
the proof. An injective family of spectra gives the same number of
isomorphism classes without dividing by the number of labellings.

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
sufficiently large order. [Solution](Solution.lean) exports the conclusion.

To see the size of the error term, let $m$ denote the effective input size
used in [TrialEstimate](ConnectedDS/TrialEstimate.lean). The construction
gives at least $2^{\binom{m}{2}}$ generating inputs and bounds $N-m$ by
$uN/\sqrt{\log N}$ for a fixed positive $u$. The loss in the exponent is
at most

$$
\binom{N}{2}-\binom{m}{2}+1
= \frac{(N-m)(N+m-1)}{2}+1
\leq \frac{uN^2}{\sqrt{\log N}}+1.
$$

[Reduction](ConnectedDS/Reduction.lean) absorbs the last unit into the
absolute constant. The abstract estimates allow a further loss in the
input count. The final application sets its coefficient to zero.

## Relation to the informal argument

The source is the authors' version 7 manuscript, identified in
[formalization.yaml](formalization.yaml). The manuscript names two
external results, the real spectral theorem and Dirichlet's theorem on primes in
arithmetic progressions. The proof uses Mathlib's proofs of both results.
See [SpectralRank](ConnectedDS/SpectralRank.lean) and
[FormExists](ConnectedDS/FormExists.lean).

Some finite estimates and intermediate proofs differ. For example, the
binary-sum estimate uses an energy argument, and the location of cliques
uses a variance estimate in an eigenbasis. The changes leave the statement
and its quantifiers intact.
The formalization targets the final theorem. It gives no practical
threshold for the onset of the bound.

The following links locate the main arguments by manuscript label.
Each entry points to a relevant Lean declaration. Several span a chain
of lemmas with different intermediate statements.

| Label | Mathematical step | Lean declaration |
| --- | --- | --- |
| `graphs` | Count isomorphism classes | [`count`](ConnectedDS/Definitions.lean) |
| `identify` | Identify a generating input | [`identify_code`](ConnectedDS/CoefficientLists.lean) |
| `unitext` | Complete an integer matrix | [`unit_extension`](ConnectedDS/UnitExtension.lean) |
| `orbits` | Choose representatives | [`core_reps`](ConnectedDS/OrbitReps.lean) |
| `input` | Build the two families | [`Window.families`](ConnectedDS/InputTheorem.lean) |
| `sep` | Bound collisions for affine maps | [`separation`](ConnectedDS/Separation.lean) |
| `subst` | Evaluate one variable | [`pole_step`](ConnectedDS/Substitution.lean) |
| `iteration` | Evaluate successive variables | [`iteration`](ConnectedDS/Iteration.lean) |
| `subs` | Realize the substitutions | [`engine_encodes`](ConnectedDS/Apparatus.lean) |
| `walkcounts` | Recover integer moments | [`equal_moments`](ConnectedDS/Calibration.lean) |
| `shortpaths` | Recognize the two paths | [`restore_core`](ConnectedDS/RestoreArm.lean) |
| `reader` | Recover the marked base | [`unpacks`](ConnectedDS/UnpackReader.lean) |
| `size` | Allocate the vertices | [`allocate`](ConnectedDS/Dimensions.lean) |
| `precovery` | Reconstruct a competitor | [`comparison`](ConnectedDS/Reassemble.lean) |
| `alllists` | Identify the list parameters | [`read_lists`](ConnectedDS/ReadLists.lean) |
| `unitsback` | Transfer the determinant conditions | [`transfer_units`](ConnectedDS/CoreSupport.lean) |
| `pick` | Choose a common attachment | [`choose_attachment`](ConnectedDS/ChooseAttachment.lean) |
| `dsjoin` | Obtain distinct connected DS graphs | [`survivors`](ConnectedDS/Stage.lean) |
| `main` | Discharge all construction hypotheses | [`trials` and `lower`](ConnectedDS/Existence.lean) |
