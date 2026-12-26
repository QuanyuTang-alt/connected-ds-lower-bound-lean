module

public import ConnectedDS.ReadStamp
public import ConnectedDS.JointBit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

omit [Fintype R] in
theorem slice_static (e : Zone) (r : R) {f : Label → ℝ} (h : spin ⬝ᵥ f = 0) :
    Static (slice (B := B) e r f) := by
  constructor
  · intro j s
    simp only [slice,slab,sheet]
    change spin ⬝ᵥ (delta r s • (delta e (region j) • f)) = 0
    rw [dotProduct_smul,dotProduct_smul,h,smul_zero,smul_zero]
  · rintro j k he (z|⟨s,p⟩) <;> simp [slice,slab,sheet,he]

theorem read_all (c : Code R D d) (x : Site B R) :
    M.probe (T.ink a d c) (M.place x) = T.ink M.guess d c x := by
  rcases c with t|⟨e,t⟩|⟨t,m,k⟩|⟨e,r,p,n⟩|⟨i,h⟩|⟨i,h,r⟩|⟨h,l,b⟩
  · exact M.visit (role_static t) x
  · exact M.visit (zone_static t e) x
  · exact M.read_stamp x t m k
  · rw [Board.ink,Board.ink]
    split
    · rename_i hp; exact M.visit (slice_static _ _ (pair_spin hp)) x
    · rw [map_zero];rfl
  · exact M.read_side i h x
  · exact M.read_half i h r x
  · exact M.read_joint h l b x

@[expose] def leftover (Q : Marked W (K ⊕ Code R D d)) (e : X ⊕ Site B R ≃ W) : Marked X K :=
  ⟨Q.graph.comap (e ∘ Sum.inl),fun k => (e ∘ Sum.inl) ⁻¹' Q.sets (.inl k)⟩

theorem cross_back {w : W} (hw : M.Outside w) (x : Site B R) :
    Q.adj w (M.place x) = ind (∃ k, w ∈ Q.sets (.inl k) ∧ x ∈ T.contacts k) := by
  rcases x with ⟨j,z|⟨r,p⟩⟩
  · exact (M.on_outside hw j z).trans (ind_false (by rintro ⟨k,_,hx⟩;exact hx)).symm
  · change Q.adj w (M.pos j r p) = ind (∃ k, w ∈ Q.sets (.inl k) ∧
      (T.contact r = some (j,k) ∧ p = lead))
    cases hr : T.contact r with
    | none => rw [M.no_contact hw hr];simp
    | some y =>
      obtain ⟨t,k⟩ := y
      rw [M.on_contact hw hr,col_eq]
      by_cases h : j = t
      · subst j
        by_cases hp : p = lead
        · simp [hp,delta]
        · simp [delta,hp,Ne.symm hp]
      · simp [Ne.symm h,delta]

theorem outside_left {e : X ⊕ Site B R ≃ W} (he : ∀ x, e (.inr x) = M.place x) (i : X) :
    M.Outside (e (.inl i)) := by
  apply M.uncovered
  rintro ⟨x,hx⟩
  rw [← he] at hx
  exact Sum.inr_ne_inl (e.injective hx)

theorem back_matrix {e : X ⊕ Site B R ≃ W} (he : ∀ x, e (.inr x) = M.place x)
    (v w : X ⊕ Site B R) :
    Q.adj (e v) (e w) = (T.model M.guess (leftover Q e) d).adj v w := by
  rw [Board.model]
  rcases v with i|x <;> rcases w with j|y
  · rw [glue_adj_l,adj_eq,adj_eq];rfl
  · rw [he,M.cross_back (M.outside_left he i),glue_adj_lr];rfl
  · rw [adj_flip,adj_flip (glue _ _ _),he,M.cross_back (M.outside_left he j),glue_adj_lr];rfl
  · rw [he,he,M.net_equal,glue_adj_r,T.core_adj]

end Comparison

end Cells
end ConnectedDS
