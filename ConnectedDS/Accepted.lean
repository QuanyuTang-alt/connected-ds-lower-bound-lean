module

public import ConnectedDS.ActiveUniform
public import ConnectedDS.UnitCount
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

open Concentration
variable {n b a u v L K w : ℕ} {B : ℝ}

abbrev Data (n r : ℕ) := SimpleGraph (Fin n) × Bundle (Fin n) r

@[expose] def goodCore (n a : ℕ) :=
  (unitSet n).filter fun G => Patterns.Uniform G a

@[expose] def targets (n r a : ℕ) : Finset (Data n r) := goodCore n a ×ˢ univ

@[expose] def accepted (n r a b : ℕ) (B : ℝ) :=
  (targets n r a).filter (fun p =>
    Ready b (assemble p.1 p.2) ∧ Controlled (assemble p.1 p.2) B)

theorem bad_ready (h : Plan n r a u v L K) (hb : 20000 ≤ b) :
    ((targets n r a).filter (fun p => ¬ Ready b (assemble p.1 p.2))).card * 16 ≤
      (targets n r a).card := by
  let P (p : Data n r) := ¬ Ready b (assemble p.1 p.2)
  have hf (G : SimpleGraph (Fin n)) (hg : G ∈ goodCore n a) :
      (univ.filter (fun z => P (G,z))).card * 16 ≤ Fintype.card (Bundle (Fin n) r) := by
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    have h' : Plan (Fintype.card (Fin n)) r a u v L K := by rw [Fintype.card_fin];exact h
    have hr := ready_tail h' (mem_filter.mp hg).2 he hb
    rw [Rare,bundle_prob G (fun H => ¬ Ready b H)] at hr
    exact (rare_iff (n := 4)).mp hr
  have he := sum_le_sum hf
  rw [sum_const,smul_eq_mul,← sum_mul] at he
  rw [targets,card_product,card_univ]
  apply le_trans _ he
  have hs (s : Finset (Data n r)) : (s.filter P).card =
      ∑ p ∈ s, if P p then 1 else 0 := (sum_boole _ _).symm
  change ((goodCore n a ×ˢ univ).filter P).card * 16 ≤ _
  rw [hs,sum_product]
  simp only [sum_boole,Nat.cast_id,le_refl]

theorem bad_control (hi : n+r ≤ 2^L)
    (hb : 0 ≤ B) (hn : ((w+4+(2*L+2)*(n+r)+1:ℕ):ℝ) ≤ B^2)
    (hc : 2^n.choose 2 ≤ (unitSet n).card * 2^w)
    (hu : (unitSet n).card ≤ (goodCore n a).card * 2) :
    ((targets n r a).filter (fun p => ¬ Controlled (assemble p.1 p.2) B)).card * 8 ≤
      (targets n r a).card := by
  let P (G : SimpleGraph (Site (Fin n) r)) := ¬ Controlled G B
  have hs : Fintype.card (Site (Fin n) r) = n+r := by simp [Site]
  have ht : Rare P (w+4) := norm_tail (L := L) hb (by rw [hs];exact hi) (by rw [hs];exact hn)
  have hh := rare_iff.mp ((rare_iff_equiv (compose (Fin n) r) P).mpr ht)
  have hle := (Nat.mul_le_mul_right (2^(w+4)) (card_le_card
    (filter_subset_filter (fun p => P (compose (Fin n) r p)) (subset_univ (targets n r a))))).trans hh
  rw [Fintype.card_prod,graph_card,Fintype.card_fin] at hle
  have h1 := hle.trans (Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ hu)))
  rw [pow_add] at h1
  unfold targets
  rw [card_product,card_univ]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*2^w by positivity)
  convert h1 using 1 <;> ring_nf; rfl

theorem accepted_count (h : Plan n r a u v L K) (hb : 20000 ≤ b)
    (hB : 0 ≤ B) (hn : ((w+4+(2*L+2)*(n+r)+1:ℕ):ℝ) ≤ B^2)
    (hc : 2^n.choose 2 ≤ (unitSet n).card * 2^w)
    (hu : (unitSet n).card ≤ (goodCore n a).card * 2) :
    (unitSet n).card * Fintype.card (Bundle (Fin n) r) ≤
      (accepted n r a b B).card * 4 := by
  have hs := h.size
  have h1 := bad_ready h hb
  have h2 := bad_control (by omega : n+r ≤ 2^L) hB hn hc hu
  have ht : targets n r a ⊆ accepted n r a b B ∪
      ((targets n r a).filter (fun p => ¬ Ready b (assemble p.1 p.2)) ∪
      (targets n r a).filter (fun p => ¬ Controlled (assemble p.1 p.2) B)) := by
    intro p hp
    simp only [accepted,mem_union,mem_filter,hp,true_and]
    tauto
  have h3 := (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hh : (targets n r a).card ≤ (accepted n r a b B).card * 2 := by omega
  rw [targets,card_product,card_univ] at hh
  exact (Nat.mul_le_mul_right _ hu).trans (by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring))

end Input
end ConnectedDS
