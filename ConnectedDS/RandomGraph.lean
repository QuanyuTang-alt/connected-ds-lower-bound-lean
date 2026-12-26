module

public import ConnectedDS.Rare
public import ConnectedDS.GraphCard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Concentration
open Chance
variable {I : Type} [Fintype I] [DecidableEq I] {n L : ℕ}

variable {d : ℕ} (e : I ≃ Fin d)

@[expose] def sample (y : I × I → Bool) : SimpleGraph I where
  Adj i j := (e i < e j ∧ y (i,j) = true) ∨ (e j < e i ∧ y (j,i) = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by simp⟩

@[expose] def partition (y : I × I → Bool) :
    SimpleGraph I × (SimpleGraph I × (I → Bool)) :=
  (sample e y,sample e (fun p => y p.swap),fun i => y (i,i))

omit [Fintype I] [DecidableEq I] in
theorem sample_lt (y : I × I → Bool) {i j : I} (hij : e i < e j) :
    (sample e y).Adj i j ↔ y (i,j) = true := by simp [sample,hij,hij.not_gt]

omit [Fintype I] [DecidableEq I] in
theorem partition_inj : Function.Injective (partition e) := by
  intro y z he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun u => u.2.1) he
  have h3 := congrArg (fun u => u.2.2) he
  funext ⟨i,j⟩
  rcases lt_trichotomy (e i) (e j) with h|h|h
  · exact Bool.eq_iff_iff.mpr ((sample_lt e y h).symm.trans
      ((iff_of_eq (congrArg (fun G : SimpleGraph I => G.Adj i j) h1)).trans (sample_lt e z h)))
  · obtain rfl := e.injective h
    exact congrFun h3 i
  · exact Bool.eq_iff_iff.mpr ((sample_lt e (fun p => y p.swap) h).symm.trans
      ((iff_of_eq (congrArg (fun G : SimpleGraph I => G.Adj j i) h2)).trans
        (sample_lt e (fun p => z p.swap) h)))

theorem partition_bij : Function.Bijective (partition e) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨partition_inj e,?_⟩
  simp only [Fintype.card_fun,Fintype.card_prod,graph_card,Fintype.card_bool,← pow_add]
  congr 1
  have hh := Nat.two_mul_choose_two (Fintype.card I)
  cases hn : Fintype.card I with
  | zero => simp
  | succ m =>
    rw [hn,Nat.succ_sub_one] at hh
    nlinarith

theorem sample_prob (P : SimpleGraph I → Prop) :
    prob (fun y => P (sample e y)) = prob P := by
  let E := Equiv.ofBijective (partition e) (partition_bij e)
  have h := prob_equiv E (fun p => P p.1)
  rw [prob_prod (fun p : SimpleGraph I × (SimpleGraph I × (I → Bool)) => P p.1)] at h
  simp only [prob,mean_const] at h
  exact h

theorem sample_rare {P : SimpleGraph I → Prop} (h : Rare (fun y => P (sample e y)) n) :
    Rare P n := by rw [Rare,← sample_prob e];exact h

end Concentration
end ConnectedDS
