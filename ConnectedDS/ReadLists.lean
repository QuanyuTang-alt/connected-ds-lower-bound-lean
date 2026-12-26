module

public import ConnectedDS.Catalog
public import ConnectedDS.JoinOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
variable {S : Scheme} {I V W K : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype K]

/-- Equality after removing the common part of the two characteristic
polynomials, written without any division. -/
@[expose] def Balanced (S : Scheme) (u v : S.Catalog I) (Z T : Marked W K) :=
  overR (spectrum Z.graph) * S.signature (Fintype.card K) v =
    overR (spectrum T.graph) * S.signature (Fintype.card K) u

/-- Recovery of all lists, with generation required only on the original side. -/
theorem read_lists (hg : 1024 ≤ S.g) (hn : 2 ≤ S.n) {u v : S.Catalog I}
    {Z T : Marked W K} {P Q : Marked V K} (hp : P.Generating)
    (hz : Z.DisjointMarks) (ht : T.DisjointMarks)
    (he : spectrum (P.attach Z) = spectrum (Q.attach T)) (hb : S.Balanced u v Z T) :
    u = v := by
  apply catalog_unique (k := Fintype.card K) hg hn
  intro t
  have ha := Marked.order_upper hp hz t
  have hl := Marked.order_lower Q ht t
  rw [he] at ha
  have hne (G : SimpleGraph W) : overR (spectrum G) ≠ 0 := by
    rw [← char_realAdj]
    exact Matrix.charpoly_monic _ |>.ne_zero
  have hm := congrArg (rootMultiplicity t) hb
  rw [rootMultiplicity_mul (mul_ne_zero (hne Z.graph) (signature_monic hg hn _ v).ne_zero),
    rootMultiplicity_mul (mul_ne_zero (hne T.graph) (signature_monic hg hn _ u).ne_zero)] at hm
  omega

end Scheme
end ConnectedDS
