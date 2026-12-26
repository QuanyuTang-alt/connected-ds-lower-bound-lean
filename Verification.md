# Verification

## Version cited in the paper

[Section 1.4](https://hexagonmath.org/pdf/2612.08567v1#page=4) of
[hexagon:2612.08567v1](https://hexagonmath.org/2612.08567v1) cites
[`ConnectedDS.main` in `Solution.lean`](https://github.com/QuanyuTang-alt/connected-ds-lower-bound-lean/blob/ccf2def05893596a6c68e85e6a819b40f9d79b9b/Solution.lean).
To reproduce the [verification run for that commit](https://github.com/QuanyuTang-alt/connected-ds-lower-bound-lean/actions/runs/51911643534),
start from a fresh clone at the cited revision.

```sh
git clone https://github.com/QuanyuTang-alt/connected-ds-lower-bound-lean.git
cd connected-ds-lower-bound-lean
git checkout --detach ccf2def05893596a6c68e85e6a819b40f9d79b9b
```

## Build and audit

The project pins Lean 4.37.1 and Mathlib in [lean-toolchain](lean-toolchain)
and [lake-manifest.json](lake-manifest.json). Run the following from the
repository root with [Elan](https://github.com/leanprover/elan) installed.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

On a machine with limited disk space, `bash scripts/cache.sh` fetches just
the Mathlib imports needed here and their dependencies. It can replace the
first command. On a machine with limited RAM, set `LEAN_NUM_THREADS=2`
before building.

## Statement and dependencies

[Challenge.lean](Challenge.lean) imports only Mathlib and contains one
deliberate `sorry` in the theorem statement. The definitions are complete.
[Solution.lean](Solution.lean) imports the proof library independently of
the challenge. The proof uses only Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The [audit](verification/Audit.lean)
checks the count against an explicit description in terms of adjacency
polynomials, with no connectedness requirement on either graph. It also
prints the transitive axiom dependencies of the main theorem, the connected
lower bound and the lemmas relating the two counts and the two descriptions
of cospectrality.

The [comparison configuration](comparator.json) selects `ConnectedDS.main`,
the logarithmic lower bound for all unlabelled DS graphs in
[Theorem 1](https://hexagonmath.org/pdf/2612.08567v1#page=2)
([TeX source](https://hexagonmath.org/src/2612.08567v1/files), label `thm:count`).
Every definition is fixed in the challenge, so there are no unspecified
definition values for the solution to supply. The source checks also compare
the definition text and theorem signatures.

## Linux verification

Use a fresh checkout on Linux with Python 3 and Bubblewrap installed and
unprivileged user namespaces available. The following commands fetch the
dependencies, build both modules in Comparator's sandbox and check the
exported result using Lean, NanoDa and con-ron.

```sh
python3 scripts/check-lean-sources.py
python3 scripts/check-statement.py
bash scripts/cache.sh
bash scripts/verify-comparator.sh
```

The [GitHub Actions workflow](.github/workflows/ci.yml) comes from
the Palomar starter project. It checks the metadata and license, builds
the proof, generates documentation, and runs Comparator. The comparison
script also prints the axiom report. These checks are separate from
[Palomar registration](https://palomar-registry.org/how-to-submit).

On the Linux runners the [preflight script](scripts/check-lean-sources.py)
excludes `.lake/packages` from the GitHub Actions tar archive. The workflow
already downloads Mathlib's own cache. Archiving that directory a second
time can exhaust the runner's disk. The hosted comparison job uses a fresh
temporary download directory and discards its compressed Mathlib archives
after extraction to make room for both Lean exports. All dependencies remain
available to the build and the checkers. Local runs keep the user's cache.

The optional [documentation project](docbuild/lakefile.lean) builds an
API reference for the four definitions and theorem in `Challenge.lean`.
Its `PalomarTemplate:docs` target keeps the name used in the starter
workflow. It runs [doc-gen4](docbuild/api/lakefile.toml) on the compiled
challenge and checks that the generated page includes all five declarations.
The index covers that module. Its import links open the corresponding Lean
and Mathlib sources, saving the cost of rebuilding thousands of dependency
pages on each run. The proof uses the root project only.

After fetching the Mathlib cache, run `lake build PalomarTemplate:docs`
in `docbuild/`. The reference is in `docbuild/.lake/build/doc/Challenge.html`.

## Provenance

[formalization.yaml](formalization.yaml) records the preprint, the
role of Codex and the scope of the review. No independent human review is claimed.

The repository uses the [Apache 2.0 license](LICENSE). The verification
scripts and workflow draw on the [Palomar starter project](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6).
The preprint is distributed separately by [Hexagon](https://hexagonmath.org/2612.08567v1).
