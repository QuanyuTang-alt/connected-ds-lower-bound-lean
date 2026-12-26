module

public import ConnectedDS.SecondBatch
public import ConnectedDS.Marked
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

open Border
abbrev Tags (b : ℕ) := Fin 3 ⊕ Extra b
variable {b K a u v L : ℕ} {S : Finset (Fin r)}

@[expose] def body (H : SimpleGraph (Site I r)) : Matrix (Vertex I r) (Vertex I r) ℤ :=
  grow (H.adjMatrix ℤ) (fromCols (fromRows 0 (1 : Matrix (Fin r) (Fin r) ℤ)) 0) (bip 1)

omit [Fintype I] [DecidableEq I] in
theorem body_graph (H : SimpleGraph (Site I r)) : Adjacency (body H) := by
  apply (adjacency_graph H).grow
  · exact adjacency_zero.grow adjacency_zero binary_one
  · exact (binary_zero.rows binary_one).cols binary_zero

@[expose] def tag (i : Fin 3) : Fin r → Vertex I r :=
  if i = 0 then endpt else if i = 1 then mid else ctr

@[expose] def model (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r)) :
    Marked (Vertex I r) (Tags b) where
  graph := (body_graph H).graph
  sets := Sum.elim (fun i => Set.range (tag i)) Z

omit [Fintype I] [DecidableEq I] in
theorem model_matrix (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r)) :
    (model H Z).graph.adjMatrix ℤ = body H := (body_graph H).matrix

@[expose] def Ready (b : ℕ) (H : SimpleGraph (Site I r)) :=
  ∃ Z : Extra b → Set (Vertex I r), (model H Z).Generating

theorem Good.ready (h : Good G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hm : Fintype.card (Vertex I r) ≤ 2^L) (hl : L ≤ 400*K+4) (hk : 1 ≤ K) (hb : 20000 ≤ b) :
    Ready b (active G σ) := by
  obtain ⟨y,hy⟩ := h.detecting hu hm hl hk hb
  let Z (i : Extra b) := {v | pad (y i) v = 1}
  have he (i : Extra b) : marks (model (active G σ) Z).sets (.inr i) = pad (y i) := by
    funext v
    simp only [marks,model,Sum.elim_inr,Z,Set.mem_ofPred_eq]
    cases v with
    | inl j => cases h' : y i j <;> simp [pad,bits,digit,h']
    | inr j => simp [pad]
  refine ⟨Z,?_⟩
  rw [Marked.Generating,model_matrix]
  apply walk_test (X_graph G σ).symm
  intro p hp t x hx hm
  exact hy p t x hx (fun i => by simpa only [he i] using hm (.inr i))

theorem ready_tail (h : Plan (Fintype.card I) r a u v L K) (hu : Border.Units (G.adjMatrix ℤ))
    (hg : Patterns.Uniform G a) (hb : 20000 ≤ b) :
    Rare (fun σ : Toss I r => ¬ Ready b (active G σ)) 4 := by
  have hur : u ≤ r := by have := h.first;have := h.second;omega
  let e : Fin u ↪ Fin r := ⟨Fin.castLE hur,Fin.castLE_injective _⟩
  let S := univ.map e
  have hs : ∀ j ∈ S, j.val < u := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact i.isLt
  have hc : S.card = u := by unfold S;rw [card_map,card_univ,Fintype.card_fin]
  exact (rare_bad h hu hg hs hc).mono
    (fun _ hn hh => hn (hh.ready hu h.maxsize h.length h.pos hb)) le_rfl

end Input
end ConnectedDS
