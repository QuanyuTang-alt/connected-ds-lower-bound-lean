module

public import ConnectedDS.FirstBatch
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

variable {b K L : ℕ} {S : Finset (Fin r)} {A : Finset (Choice I r)}

theorem exception_list (hm : Fintype.card (Vertex I r) ≤ 2^L)
    (h : ∀ t : ZeroField, left (X G σ) t (A.image pad) = 0) :
    ∃ T : Finset Mode, T.card ≤ 2^(1+4*L) ∧
      ∀ c, 0 < hidden G σ c A → c ∈ T := by
  have ha := X_graph G σ
  have hx : ∀ u : ↥(A.image pad), ∀ i, |(u.val i : ℝ)| ≤ (2^L : ℕ) := by
    rintro ⟨u,hu⟩ i
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    exact (pad_bound y i).trans (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2^L))
  obtain ⟨s,hc,hp⟩ := bad_marks ha.symm (bound_one ha) hm hx (rank_zero.mp h)
  obtain ⟨T,ht,ht'⟩ := high_list (A := X G σ) (W := A.image pad) (H := 0) hm
    ⟨s,hc,fun p _ he t => (rank_zero.mpr (hp p he) t).le⟩ (fun t => (h t).le)
  exact ⟨T,ht.trans (cost_bound L),ht'⟩

theorem Good.batches (h : Good G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hm : Fintype.card (Vertex I r) ≤ 2^L) (hl : L ≤ 400*K+4) (hk : 1 ≤ K) (hb : 20000 ≤ b) :
    ∃ x y : Draw I r b, ∀ c : Mode, hidden G σ c (univ.image y ∪ univ.image x) = 0 := by
  obtain ⟨x,hx,hx'⟩ := h.first_batch hu hm hl hb
  obtain ⟨T,hc,ht⟩ := exception_list hm hx
  have h2 := h.batch (A := univ.image x) (U := highMode K) hu le_rfl
    (fun _ ht => .inr ht) ⟨T,hc,fun _ _ => ht _⟩
    (by nlinarith : (K+2)*8197+(1+(1+4*L)) ≤ (K+1)*b)
  obtain ⟨y,hy⟩ := avoid h2
  refine ⟨x,y,fun c => ?_⟩
  rcases cover_modes K c with ⟨k,hk,hc⟩|hc|hc
  · exact Nat.eq_zero_of_le_zero ((hidden_mono _ _ _ subset_union_right).trans (hx' k hk c hc).le)
  · exact Nat.eq_zero_of_not_pos fun hn => hy ⟨c,hc,hn⟩
  · omega

abbrev Extra (b : ℕ) := Fin (4*b) ⊕ Fin (4*b)

theorem Good.detecting (h : Good G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hm : Fintype.card (Vertex I r) ≤ 2^L) (hl : L ≤ 400*K+4) (hk : 1 ≤ K) (hb : 20000 ≤ b) :
    ∃ y : Extra b → Choice I r, ∀ (p : ℕ) [Fact p.Prime],
      Detects (PrimeField p) (X G σ) (fun i => pad (y i)) := by
  obtain ⟨x,y,hxy⟩ := h.batches hu hm hl hk hb
  refine ⟨Sum.elim x y,fun p hp t v hv hv' => ?_⟩
  let c : Mode := ⟨some ⟨p,hp.out⟩,t⟩
  have hh : left (X G σ) t ((univ.image y ∪ univ.image x).image pad) = 0 := hxy c
  apply left_zero.mp hh
  refine ⟨hv,?_⟩
  intro u h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  rcases mem_union.mp hw with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hv' (.inr i)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hv' (.inl i)

end Input
end ConnectedDS
