module

public import ConnectedDS.ModelIso
public import ConnectedDS.OrbitReps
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
variable {n w a b L : ℕ} {D : ℝ}

abbrev Exterior (n r b : ℕ) := Marked (Vertex (Fin n) r) (Tags b)

@[expose] def Valid (P : Exterior n r b) (D : ℝ) :=
  P.Generating ∧ ∃ (H : SimpleGraph (Site (Fin n) r)) (Z : Extra b → Set (Vertex (Fin n) r)),
    P = model H Z ∧ H.comap Sum.inl ∈ unitSet n ∧ Controlled H D

@[expose] def Covers (A : Finset (Exterior n r b)) :=
  ∀ H : SimpleGraph (Site (Fin n) r), H.comap Sum.inl ∈ unitSet n →
    ∀ Z : Extra b → Set (Vertex (Fin n) r), ∃ Q ∈ A, Q.Same (model H Z)

theorem take_generating (n r a b : ℕ) (D : ℝ) :
    ∃ B : Finset (Exterior n r b), (∀ P ∈ B, Valid P D) ∧ Marked.Irredundant B ∧
      (accepted n r a b D).card ≤ B.card * (n+3*r).factorial := by
  let T := accepted n r a b D
  have hh (z : T) : Ready b (assemble z.val.1 z.val.2) := (mem_filter.mp z.2).2.1
  choose Z hz using hh
  let f (z : T) := model (assemble z.val.1 z.val.2) (Z z)
  let s := univ.image f
  have hi {x y : T} (h : (f x).graph = (f y).graph) : x = y :=
    Subtype.ext (assemble_inj (model_unique h))
  have he : s.card = T.card := by
    have hf : Function.Injective f := fun _ _ h => hi (congrArg Marked.graph h)
    unfold s
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_coe]
  have hq (P) (hP : P ∈ s) (Q) (hQ : Q ∈ s) (h : P.graph = Q.graph) : P = Q := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hP
    obtain ⟨y,_,rfl⟩ := mem_image.mp hQ
    exact congrArg f (hi h)
  obtain ⟨B,hb,hr,hc⟩ := Orbit.count_reps s hq
  rw [he,Fintype.card_perm,card_vertex,Fintype.card_fin] at hc
  refine ⟨B,?_,hr,hc⟩
  intro P hp
  obtain ⟨z,_,rfl⟩ := mem_image.mp (hb hp)
  obtain ⟨ht,_,hd⟩ := mem_filter.mp z.2
  exact ⟨hz z,_,Z z,rfl,(assemble_left _ _).symm ▸
    (mem_filter.mp (mem_product.mp ht).1).1,hd⟩

theorem take_cover (hn : n ≤ 2^L) (hu : 2^n.choose 2 ≤ (unitSet n).card * 2^w)
    (hr : L*n+w ≤ r*(n-2*r)) (b : ℕ) :
    ∃ A : Finset (Exterior n r b), Covers A ∧
      A.card * n.factorial ≤ (unitSet n).card * Fintype.card (Bundle (Fin n) r) *
        2^(n+L*(3*r)+1+(n+3*r)*(8*b)) := by
  obtain ⟨R,_,hc,hi⟩ := Orbit.core_reps hn hu hr
  let E := Extra b → Set (Vertex (Fin n) r)
  let T := R ×ˢ ((univ : Finset (Bundle (Fin n) r)) ×ˢ (univ : Finset E))
  let f (z : SimpleGraph (Fin n) × Bundle (Fin n) r × E) := model (assemble z.1 z.2.1) z.2.2
  refine ⟨T.image f,?_,?_⟩
  · intro H hH Z
    obtain ⟨G,hG,⟨e⟩⟩ := hc _ hH
    obtain ⟨B,Y,he⟩ := model_core H Z e
    exact ⟨_,mem_image_of_mem f (show (G,B,Y) ∈ T from
      mem_product.mpr ⟨hG,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩),he⟩
  have hE : Fintype.card E = 2^((n+3*r)*(8*b)) := by
    unfold E
    rw [Fintype.card_fun,Fintype.card_set,card_vertex,Fintype.card_fin,
      Fintype.card_sum,Fintype.card_fin,show 4*b+4*b = 8*b by omega,← pow_mul]
  apply (Nat.mul_le_mul_right _ card_image_le).trans
  unfold T
  rw [card_product,card_product,card_univ,card_univ,hE,pow_add _ (n+L*(3*r)+1)]
  convert Nat.mul_le_mul_right (Fintype.card (Bundle (Fin n) r)*2^((n+3*r)*(8*b))) hi using 1 <;> ring

end Input
end ConnectedDS
