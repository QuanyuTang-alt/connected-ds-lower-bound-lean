module

public import ConnectedDS.GraphUnits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

open Border Patterns
variable {n m a b L : ℕ}

theorem induced_count (hn : m+3*a+10 ≤ n)
    (hb : (n^2)^(a+a+1) < 2^b) :
    (univ.filter (fun G : SimpleGraph (Fin m) => Uniform G a)).card ≤
      (unitSet (m+overhead a b)).card * (m+overhead a b)^m := by
  let d := m+overhead a b
  let T := unitSet d ×ˢ (univ : Finset (Fin m → Fin d))
  have ht : T.card = (unitSet d).card * d^m := by
    simp only [T,card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [← ht]
  apply le_trans _ (card_image_le (f := fun z : SimpleGraph (Fin d) × (Fin m → Fin d) =>
    z.1.comap z.2) (s := T))
  apply card_le_card
  intro G hG
  obtain ⟨H,hH,f,hf⟩ := extend_unit (mem_filter.mp hG).2 hn hb
  exact mem_image.mpr ⟨(H,f),mem_product.mpr ⟨hH,mem_univ _⟩,hf⟩

theorem bulk_uniform (hn : n+2 ≤ 2^L) (hL : 10*(L+1) ≤ a) :
    2^n.choose 2 ≤ (univ.filter (fun G : SimpleGraph (Fin n) => Uniform G a)).card * 2 := by
  have hh := Patterns.tail (I := Fin n) (k := 1) (by simpa using hn) hL (by nlinarith)
  rw [Fintype.card_fin,pow_one] at hh
  have ht := card_filter_add_card_filter_not (s := univ)
    (p := fun G : SimpleGraph (Fin n) => Uniform G a)
  rw [card_univ,graph_card,Fintype.card_fin] at ht
  omega

theorem choose_diff (m d : ℕ) :
    (m+d).choose 2 ≤ m.choose 2 + (m+d)*d := by
  rw [choose_two_add]
  have hh := Nat.two_mul_choose_two d
  nlinarith [Nat.mul_le_mul_left d (Nat.sub_le d 1)]

theorem unit_count (hn : n+2 ≤ 2^L) (hL : 10*(L+1) ≤ a)
    (he : overhead a b ≤ n) (hb : (n^2)^(a+a+1) < 2^b) :
    2^n.choose 2 ≤ (unitSet n).card * 2^(1+n*(overhead a b+L)) := by
  let m := n-overhead a b
  have hm : m+overhead a b = n := Nat.sub_add_cancel he
  have h' : m+3*a+10 ≤ n := by unfold overhead extra at hm; nlinarith
  have hl : m ≤ n := Nat.sub_le _ _
  have hm' : m+2 ≤ 2^L := by omega
  have hm'' := (bulk_uniform hm' hL).trans (Nat.mul_le_mul_right _ (induced_count h' hb))
  rw [hm] at hm''
  have hpow : n^m ≤ (2^L)^n := by
    have hn' : n ≤ 2^L := by omega
    gcongr
    exact Nat.one_le_two_pow
  have hd := choose_diff m (overhead a b)
  rw [hm] at hd
  calc
    _ ≤ 2^(m.choose 2+n*overhead a b) := Nat.pow_le_pow_right (by decide) hd
    _ = 2^m.choose 2 * 2^(n*overhead a b) := pow_add _ _ _
    _ ≤ (unitSet n).card * n^m * 2 * 2^(n*overhead a b) := Nat.mul_le_mul_right _ hm''
    _ ≤ (unitSet n).card * (2^L)^n * 2 * 2^(n*overhead a b) := by gcongr
    _ = _ := by rw [Nat.mul_add,pow_add,pow_add,pow_one,Nat.mul_comm n L,pow_mul];ring

theorem conditioned_uniform {k : ℕ} (hn : n+2 ≤ 2^L) (hL : 10*(L+1) ≤ a)
    (hk : 4*(k+1) ≤ a^2) (hu : 2^n.choose 2 ≤ (unitSet n).card * 2^k) :
    (unitSet n).card ≤ ((unitSet n).filter (fun G => Uniform G a)).card * 2 := by
  have hh := Patterns.tail (I := Fin n) (by simpa using hn) hL hk
  rw [Fintype.card_fin,pow_succ'] at hh
  have hc := card_le_card (filter_subset_filter (fun G => ¬ Uniform G a)
    (subset_univ (unitSet n)))
  have ht := (Nat.mul_le_mul_right _ hc).trans (hh.trans hu)
  rw [← mul_assoc] at ht
  have hl := Nat.le_of_mul_le_mul_right ht (by positivity)
  have ha := card_filter_add_card_filter_not (s := unitSet n) (p := fun G => Uniform G a)
  omega

end ConnectedDS
