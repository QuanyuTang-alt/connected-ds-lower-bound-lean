module

public import ConnectedDS.CellBoard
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

abbrev Solo := Fin 3 ⊕ Axis × Bool
abbrev Kind (R : Type) := Solo ⊕ R
abbrev Node (R : Type) := Solo ⊕ R × Label
abbrev Site (B : ℕ) (R : Type) := Fin B × Node R
abbrev hub : Solo := .inl 0
abbrev gate : Solo := .inl 1
abbrev link : Solo := .inl 2
abbrev side (i : Axis) (b : Bool) : Solo := .inr (i,b)

@[expose] def kind : Node R → Kind R
  | .inl z => .inl z
  | .inr x => .inr x.1

@[expose] def half (i : Axis) (b : Bool) (p : Label) := ind (bit p i = b)
@[expose] def joiner : Solo → Label → ℝ
  | .inl i, _ => delta i 0
  | .inr (i,b), p => half i b p

theorem half_eq (i b p) : half i b p = (1 + tone b * wave i p)/2 := by
  unfold half wave
  cases b <;> cases bit p i <;> norm_num [ind,tone]

theorem half_spin (i b) : half i b ⬝ᵥ spin = 0 := by
  have e : half i b = (2:ℝ)⁻¹ • ((1 : Label → ℝ) + tone b • wave i) := by
    funext p; simp [half_eq];ring
  rw [e,smul_dotProduct,add_dotProduct,smul_dotProduct,wave_spin]
  simp [dotProduct,spin_sum]

theorem joiner_spin (z : Solo) : joiner z ⬝ᵥ spin = 0 := by
  rcases z with z|⟨i,b⟩
  · simp [joiner,dotProduct,← mul_sum,spin_sum]
  · exact half_spin _ _

theorem joiner_binary (z : Solo) (p : Label) : Binary (joiner z p) := by
  rcases z with z|⟨i,b⟩
  · exact delta_binary _ _
  · exact ind_binary _

theorem half_sum (i b) : ∑ p, half i b p = 8 := by
  simp only [half_eq,div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum,wave_sum,
    sum_const,card_univ,label_count,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num

@[expose] def together : Solo → Solo → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr _ => i = 0
  | .inr _, .inl i => i = 0
  | .inr (i,b), .inr (j,c) => i ≠ j ∧ b = c

theorem together_symm (z t : Solo) : together z t ↔ together t z := by
  rcases z with z|⟨i,b⟩ <;> rcases t with t|⟨j,c⟩ <;> simp [together,or_comm,eq_comm]

@[expose] def road (z t : Solo) (j k : Fin B) : ℝ :=
  if z = link ∧ t = hub then ind (j.val+1 = k.val)
  else if z = hub ∧ t = link then ind (k.val+1 = j.val)
  else ind (together z t) * delta j k

theorem road_symm (z t : Solo) (j k : Fin B) : road z t j k = road t z k j := by
  rw [road,road,together_symm z t,delta_symm j k]
  split_ifs <;> simp_all [hub,link]

theorem road_diag (z : Solo) (j : Fin B) : road z z j j = 0 := by
  have hh : ¬ (z = link ∧ z = hub) := by simp [link,hub];grind
  have ht : ¬together z z := by rcases z with z|⟨i,b⟩ <;> simp [together]
  simp [road,hh,show ¬(z = hub ∧ z = link) from mt And.symm hh,ht]

theorem Binary.mul {x y : ℝ} (h : Binary x) (g : Binary y) : Binary (x*y) := by
  rcases h with rfl|rfl
  · simp [Binary]
  · rwa [one_mul]

theorem road_binary (z t : Solo) (j k : Fin B) : Binary (road z t j k) := by
  rw [road]
  split_ifs <;> first | exact ind_binary _ | exact (ind_binary _).mul (delta_binary _ _)

theorem road_step (z t : Solo) : EdgeStep (B := B) (road z t) := by
  by_cases h : z = link ∧ t = hub
  · exact ⟨true,false,fun j k hn => by simpa [road,h,ind] using hn⟩
  by_cases g : z = hub ∧ t = link
  · exact ⟨false,true,fun j k hn => by simpa [road,h,g,ind,eq_comm] using hn⟩
  refine ⟨false,false,fun j k hn => ?_⟩
  have he : j = k := by by_contra hc;simp [road,h,g,delta,hc] at hn
  rw [he]

end Cells
end ConnectedDS
