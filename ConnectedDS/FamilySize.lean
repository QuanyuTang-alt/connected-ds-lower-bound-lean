module

public import ConnectedDS.InputFamilies
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

variable {n b L w a u v K : ℕ} {D : ℝ}

theorem fact_diff (n d L : ℕ) (h : n+d ≤ 2^L) :
    (n+d).factorial ≤ n.factorial * 2^(L*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,Nat.mul_succ,pow_add,← mul_assoc,mul_comm]
    exact Nat.mul_le_mul (ih (by omega)) h

theorem class_ratio {S A B : ℕ} (hn : 1 ≤ n) (hr : 3*r ≤ n) (hl : L*(3*r) ≤ n)
    (hm : n+3*r ≤ 2^L) (ha : A*n.factorial ≤ S*2^(n+L*(3*r)+1+(n+3*r)*(8*b)))
    (hb : S ≤ B*(n+3*r).factorial*4) :
    A+B ≤ B*2^((16*b+7)*n) := by
  let t := n+L*(3*r)+1+(n+3*r)*(8*b)
  have h1 : A ≤ B*2^(L*(3*r)+2+t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
    apply ha.trans
    have he := hb.trans (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left B (fact_diff n (3*r) L hm)))
    apply (Nat.mul_le_mul_right _ he).trans
    rw [pow_add _ (L*(3*r)+2),pow_add _ (L*(3*r))]
    unfold t
    exact le_of_eq (by ring)
  have h2 : L*(3*r)+2+t+1 ≤ (16*b+7)*n := by
    unfold t
    nlinarith [Nat.mul_le_mul_right (8*b) hr]
  apply le_trans _ (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) h2))
  rw [pow_succ,← mul_assoc,mul_two]
  exact Nat.add_le_add h1 (Nat.le_mul_of_pos_right _ (by positivity))

theorem class_total {S B : ℕ} (hr : 3*r ≤ n) (hm : n+3*r ≤ 2^L)
    (hl : L*(n+3*r)+w+2 ≤ r*(n-2*r))
    (hu : 2^n.choose 2 ≤ S * 2^w) (hb : S ≤ B*(n+3*r).factorial*4) :
    2^(n-r).choose 2 ≤ B := by
  have hc : (n-r).choose 2+(L*(n+3*r)+w+2) ≤ n.choose 2 := by
    have h := choose_two_add (n-r) r
    rw [Nat.sub_add_cancel (by omega)] at h
    have he := Nat.mul_le_mul_left r (show n-2*r ≤ n-r by omega)
    rw [mul_comm r (n-r)] at he
    omega
  have ht := Nat.factorial_le_pow (n+3*r)
  have ht' := ht.trans (Nat.pow_le_pow_left hm _)
  rw [← pow_mul] at ht'
  have h1 := hu.trans (Nat.mul_le_mul_right _ (hb.trans
    (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left B ht'))))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(L*(n+3*r)+w+2) by positivity)
  rw [← pow_add]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
  apply h1.trans
  rw [pow_add _ (L*(n+3*r)+w),pow_add _ (L*(n+3*r))]
  exact le_of_eq (by ring)

structure Families (n r b : ℕ) (D : ℝ) (A B : Finset (Exterior n r b)) : Prop where
  sub : B ⊆ A
  reps : Marked.Irredundant B
  valid : ∀ P ∈ B, Valid P D
  cover : Covers A
  total : 2^(n-r).choose 2 ≤ B.card
  ratio : A.card ≤ B.card * 2^((16*b+7)*n)

theorem families (h : Plan n r a u v L K) (hb : 20000 ≤ b)
    (hD : 0 ≤ D) (hd : ((w+4+(2*L+2)*(n+r)+1:ℕ):ℝ) ≤ D^2)
    (hc : 2^n.choose 2 ≤ (unitSet n).card * 2^w)
    (hu : (unitSet n).card ≤ (goodCore n a).card * 2)
    (hn : 1 ≤ n) (hr : 3*r ≤ n) (hl : L*(3*r) ≤ n)
    (hw : L*(n+3*r)+w+2 ≤ r*(n-2*r)) :
    ∃ A B, Families n r b D A B := by
  have hm := h.size
  have hw' : L*n+w ≤ r*(n-2*r) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left L (Nat.le_add_right n (3*r))) w) (by omega)
  obtain ⟨A,hA,hA'⟩ := take_cover (by omega : n ≤ 2^L) hc hw' b
  obtain ⟨B,hB,hB',hB''⟩ := take_generating n r a b D
  have hs := (accepted_count h hb hD hd hc hu).trans (Nat.mul_le_mul_right 4 hB'')
  refine ⟨A ∪ B,B,subset_union_right,hB',hB,?_,class_total hr hm hw ?_ hs,
    (card_union_le _ _).trans (class_ratio hn hr hl hm hA' hs)⟩
  · intro H hH Z
    obtain ⟨P,hp,he⟩ := hA H hH Z
    exact ⟨P,mem_union_left _ hp,he⟩
  · apply hc.trans
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ Fintype.card_pos)

end Input
end ConnectedDS
