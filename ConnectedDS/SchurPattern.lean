module

public import ConnectedDS.Principal
public import ConnectedDS.PatternCard
public import ConnectedDS.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

@[expose] def Large (G : SimpleGraph I) (j : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (φ : ℤ[X] →+* F),
    nullity ((charmatrix (G.adjMatrix ℤ)).map φ) = j

@[expose] def outside (s : Finset I) (G : SimpleGraph I) : Marked ↥s ↥(sᶜ) :=
  ⟨G.induce (s : Set I),fun j => {i : ↥s | G.Adj i.val j.val}⟩

@[expose] def inside (s : Finset I) (G : SimpleGraph I) : Finset (↥(sᶜ) × ↥(sᶜ)) :=
  univ.filter fun z => G.Adj z.1 z.2

@[expose] def probes {V K : Type} [Fintype V] [DecidableEq V] [DecidableEq K]
    (M : Marked V K) (z : K × K) : ℤ[X] :=
  if z.1 = z.2 then 0 else M.responseKernel.num z.1 z.2

theorem separate (s : Finset I) (G H : SimpleGraph I) (h : outside s G = outside s H)
    (hi : inside s G = inside s H) : G = H := by
  have h1 := congrArg Marked.graph h
  have h2 := congrArg Marked.sets h
  have hc (i j : I) (a : i ∈ s) (b : j ∉ s) : G.Adj i j ↔ H.Adj i j :=
    Iff.of_eq (congrArg (fun f => (⟨i,a⟩ : ↥s) ∈ f ⟨j,mem_compl.mpr b⟩) h2)
  ext i j
  by_cases a : i ∈ s <;> by_cases b : j ∈ s
  · exact Iff.of_eq (congrArg (fun g => g.Adj ⟨i,a⟩ ⟨j,b⟩) h1)
  · exact hc i j a b
  · rw [G.adj_comm,H.adj_comm]; exact hc j i b a
  · let z : ↥(sᶜ) × ↥(sᶜ) := (⟨i,mem_compl.mpr a⟩,⟨j,mem_compl.mpr b⟩)
    simpa [inside,z] using (show z ∈ inside s G ↔ z ∈ inside s H from by rw [hi])

theorem outer_shift (s : Finset I) (G : SimpleGraph I) (φ : ℤ[X] →+* F) :
    ((charmatrix (G.adjMatrix ℤ)).map φ).submatrix (Subtype.val : ↥s → I) Subtype.val =
      (outside s G).polyShift.map φ := by
  ext i j
  rw [submatrix_apply,Matrix.map_apply, Matrix.map_apply, charmatrix_apply,
      Marked.polyShift,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul, Matrix.one_apply,
      diagonal_apply]
  congr 2
  · by_cases h : i = j
    · subst j; simp
    · simp [h,show (i : I) ≠ j from mt Subtype.ext h]

theorem lower_block (s : Finset I) (G : SimpleGraph I) (φ : ℤ[X] →+* F) (i : ↥(sᶜ)) (j : ↥s) :
    ((charmatrix (G.adjMatrix ℤ)).map φ) i j =
      -φ (((incidence (outside s G).sets).map C) j i) := by
  have h : (i : I) ≠ j := fun h => mem_compl.mp i.2 (h.symm ▸ j.2)
  rw [Matrix.map_apply,charmatrix_apply_ne _ _ _ h,map_neg,Matrix.map_apply]
  have he : G.adjMatrix ℤ i j = incidence (outside s G).sets j i := by
    rw [SimpleGraph.adjMatrix_apply,incidence,Matrix.of_apply,marks]
    exact if_congr (G.adj_comm _ _) rfl rfl
  rw [he]

theorem recorded {G : SimpleGraph I} {j : ℕ} (hj : Large G j) :
    ∃ s : Finset I, s.card + j = Fintype.card I ∧
      inside s G ∈ all (probes (outside s G)) := by
  obtain ⟨F,hF,φ,hj⟩ := hj
  let _ := hF
  let A := (charmatrix (G.adjMatrix ℤ)).map φ
  have h : Aᵀ = A := by
    change ((charmatrix (G.adjMatrix ℤ))ᵀ).map φ = _
    rw [← Matrix.charmatrix_transpose,SimpleGraph.transpose_adjMatrix]
  obtain ⟨s,hs,hp,he⟩ := principal A h
  refine ⟨s,by rw [hs,← hj]; exact rank_null A,mem_filter.mpr ⟨mem_univ _,F,hF,φ,?_⟩⟩
  rintro ⟨i,k⟩
  rw [inside,mem_filter,and_iff_right (mem_univ _),probes]
  by_cases hn : i = k
  · subst k; simp
  let D := outside s G
  let Y := (incidence D.sets).map C
  let P : Matrix ↥s ↥s F := A.submatrix (Subtype.val : ↥s → I) Subtype.val
  have hv : P.adjugate = D.polyShift.adjugate.map φ := by
    rw [show P = D.polyShift.map φ from outer_shift s G φ]
    exact (φ.map_adjugate _).symm
  have eq : P.det * A i k = φ (D.responseKernel.num i k) := by
    change _ = φ ((Yᵀ * D.polyShift.adjugate * Y) i k)
    have he' := congrArg (fun M => M i.val k.val) he
    rw [Matrix.smul_apply,smul_eq_mul] at he'
    refine he'.trans ?_
    change _ = ((Yᵀ * D.polyShift.adjugate * Y).map φ) i k
    rw [Matrix.map_mul,Matrix.map_mul,← hv]
    simp only [Matrix.mul_apply,transpose_apply,submatrix_apply,id_eq]
    dsimp only [A]
    simp only [lower_block,neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib]
    rfl
  dsimp only
  change P.det ≠ 0 at hp
  rw [ite_eq_right hn,← eq,mul_ne_zero_iff,and_iff_right hp]
  have hk : i.val ≠ k.val := mt Subtype.ext hn
  by_cases g : G.Adj i k <;> simp [A,charmatrix_apply_ne _ _ _ hk,SimpleGraph.adjMatrix_apply,g]

end Patterns
end ConnectedDS
