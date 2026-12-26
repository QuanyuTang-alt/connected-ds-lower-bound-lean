module

public import ConnectedDS.FeatureGram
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
variable {B : ℕ} {R K L D : Type}

variable {a b : Fin B → L} {T : Board B R K L D} {d : ℕ} {u : Mirror (Fin B) (Fin B)}

structure Aligned (T : Board B R K L D) (d : ℕ) (a b : Fin B → L)
    (u : Mirror (Fin B) (Fin B)) : Prop where
  ones : u.apply 1 = 1
  bits : ∀ i, u.apply (T.bitval a i) = T.bitval b i
  products : ∀ i j t, u.apply (T.joint a i j t) = T.joint b i j t
  regions : ∀ e, u.apply (fun j => delta e (region j)) = fun j => delta e (region j)
  digits : ∀ m (k : Fin d), u.apply (fun j => ind (digit (tally m j) k.val)) =
    fun j => ind (digit (tally m j) k.val)

theorem diff_gram [Fintype R] (x y : Fin B → ℝ) :
    diffSide (R := R) 0 x ⬝ᵥ diffSide 0 y = 2*(x ⬝ᵥ y) := by
  conv_lhs => arg 2; rw [diffSide]
  rw [dotProduct_sub,dot_box,dot_box]
  simp only [diffSide_eq,show delta (0 : Axis) 0 = 1 by simp [delta],tone,
    Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul,sum_neg_distrib]
  change x ⬝ᵥ y - -(x ⬝ᵥ y) = _
  ring

@[expose] def Stats [Fintype R] (T : Board B R K L D) (d : ℕ) (a b : Fin B → L) :=
  ∀ i j, T.ink a d i ⬝ᵥ T.ink a d j = T.ink b d i ⬝ᵥ T.ink b d j

theorem Stats.align [Fintype D] [Fintype R] (h : Stats T d a b) :
    ∃ u, Aligned T d a b u := by
  have hh (i j : Feature D d) : T.data a d i ⬝ᵥ T.data a d j = T.data b d i ⬝ᵥ T.data b d j := by
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    rw [← diff_gram (R := R),← diff_gram (R := R)]
    simp only [T.feature_eq,sub_dotProduct,dotProduct_sub]
    unfold Stats at h
    simp only [h]
  obtain ⟨v,hv⟩ := Mirror.exists_of_gram rfl hh
  exact ⟨v,hv (.inl ()),fun i => hv (.inr (.inr (.inr (.inl i)))),
    fun i j t => hv (.inr (.inr (.inr (.inr (i,j,t))))),
    fun e => hv (.inr (.inl e)),fun m k => hv (.inr (.inr (.inl (m,k))))⟩

namespace Aligned
variable (h : Aligned T d a b u)
include h

theorem fix_end {j : Fin B} (he : ∃ e, endAt e j) : u.apply (delta j) = delta j := by
  obtain ⟨e,he⟩ := he
  have hh : (fun k : Fin B => delta (some e) (region k)) = delta j := by
    funext k
    by_cases hk : j = k
    · subst k; simp [delta,(region_end T.many j e).mpr he]
    · have hne : some e ≠ region k :=
        fun hg => hk (end_inj he ((region_end T.many k e).mp hg.symm))
      simp [delta,hne,hk]
  exact hh ▸ h.regions (some e)

theorem end_value {j : Fin B} (he : ∃ e, endAt e j) (f : Fin B → ℝ) :
    u.apply f j = f j := by
  have hh := u.dot (delta j) f
  rwa [h.fix_end he,delta_dot,delta_dot] at hh

theorem pair_mul (i l : D) :
    u.apply (T.bitval a i * T.bitval a l) = T.bitval b i * T.bitval b l :=
  h.products i l false

theorem single (r s : R) :
    u.apply (fun j => delta (T.perm (a j) r) s) = fun j => delta (T.perm (b j) r) s := by
  obtain ⟨l,hl⟩ := T.coord r s
  have hh := h.bits l
  have he (c : Fin B → L) : T.bitval c l = fun j => delta (T.perm (c j) r) s :=
    funext fun j => hl _
  rwa [he,he] at hh
end Aligned

end Cells
end ConnectedDS
