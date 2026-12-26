module

public import ConnectedDS.ProbeSize
public import ConnectedDS.SchurPattern
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns

theorem probe_count {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (D : Marked V K) {n : ℕ} (ha : Fintype.card K ≤ n) (hb : Fintype.card V ≤ n) :
    (all (probes D)).card ≤ (n+2)^8 := by
  have hh (i : K × K) : Fits (probes D i) (Fintype.card V)
      ((2:ℝ)^((Fintype.card V+2)^2)) := by
    rw [probes]
    split
    · exact Fits.zero (by positivity)
    · exact (D.responseKernel_bound.num _ _).mono le_rfl (height_cap _)
  exact (count hh).trans (by rw [Fintype.card_prod]; exact cost_bound ha hb)

variable {I : Type} [Fintype I] [DecidableEq I] {j : ℕ}

@[expose] def recordedSet (s : Finset I) :=
  univ.filter (fun G : SimpleGraph I => inside s G ∈ all (probes (outside s G)))

theorem card_recordedSet (s : Finset I) :
    (recordedSet s).card ≤ 2^(s.card.choose 2+s.card*(sᶜ).card) * (Fintype.card I+2)^8 := by
  let f (G : SimpleGraph I) := ((outside s G).graph,(outside s G).sets)
  let T := (univ : Finset (SimpleGraph ↥s × (↥(sᶜ) → Set ↥s)))
  let R := fun z : SimpleGraph ↥s × (↥(sᶜ) → Set ↥s) => all (probes (Marked.mk z.1 z.2))
  have ht : T.card = 2^(s.card.choose 2+s.card*(sᶜ).card) := by
    rw [show T = univ from rfl,card_univ,Fintype.card_prod,graph_card,Fintype.card_fun,Fintype.card_set,pow_add,pow_mul,Fintype.card_coe,Fintype.card_coe]
  rw [← ht]
  apply record_bound (recordedSet s) T f (inside s) R (fun _ _ => mem_univ _)
  · exact fun a h => (mem_filter.mp h).2
  · intro G _ H _ h he
    exact separate _ G H (congrArg (fun p => Marked.mk p.1 p.2) h) he
  · intro z _
    apply probe_count <;> rw [Fintype.card_coe] <;> exact card_le_univ _

@[expose] def exceptional (I : Type) [Fintype I] [DecidableEq I] (j : ℕ) :=
  univ.filter (fun G : SimpleGraph I => Large G j)

theorem card_exceptional (hj : j ≤ Fintype.card I) :
    (exceptional I j).card * 2^(j.choose 2) ≤
      (Fintype.card I)^j * (2^((Fintype.card I).choose 2)*(Fintype.card I+2)^8) := by
  let n := Fintype.card I
  let S := (univ : Finset I).powersetCard (n-j)
  have hc : S.card ≤ n^j := by
    rw [show S = univ.powersetCard (n-j) from rfl,card_powersetCard,card_univ,
      Nat.choose_symm hj]
    exact Nat.choose_le_pow _ _
  have hs : exceptional I j ⊆ S.biUnion recordedSet := by
    intro G h
    obtain ⟨s,hj',hm⟩ := recorded (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
    unfold n
    omega
  apply (Nat.mul_le_mul_right _ (card_le_card hs)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  apply union_bound
  intro s h
  have he : s.card + j = n := by
    rw [(mem_powersetCard.mp h).2,Nat.sub_add_cancel hj]
  have h' : (sᶜ).card = j := by rw [card_compl];unfold n at he;omega
  apply (Nat.mul_le_mul_right _ (card_recordedSet s)).trans
  rw [h',mul_right_comm,← pow_add,add_right_comm,← choose_two_add,he]

end Patterns
end ConnectedDS
