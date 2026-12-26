module

public import ConnectedDS.Coding
public import ConnectedDS.ReadWord
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace QuaternionWord
variable {j d B : ℕ}

@[expose] def symbolMatrix (v : Fin (2^j)) : M := matrix (bits v)

theorem gram_symbol (v : Fin (2^j)) :
    (symbolMatrix v)ᵀ * symbolMatrix v = ((5 : ℤ)^j) • (1 : M) := by
  simpa [symbolMatrix] using matrix_gram (bits v)

theorem gram_symbol' (v : Fin (2^j)) :
    symbolMatrix v * (symbolMatrix v)ᵀ = ((5 : ℤ)^j) • (1 : M) := by
  simpa [symbolMatrix] using matrix_gram' (bits v)

theorem product_symbols (s : List (Fin (2^j))) :
    (s.map symbolMatrix).prod = matrix (s.flatMap bits) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatMap_cons]
    simp only [symbolMatrix,matrix,List.map_append,List.prod_append]

@[expose] def product (u : Word (2^j) d B) : M :=
  ((Word.symbols u).map symbolMatrix).prod

theorem product_gram (u : Word (2^j) d B) :
    (product u)ᵀ * product u = ((5 : ℤ) ^ (B*(d*2^j)*j)) • (1 : M) := by
  rw [product, product_symbols, matrix_gram, length_encoded length_bits, Word.length_symbols]

theorem product_injective : Function.Injective
    (fun u : Word (2^j) d B => fun i => product u i 0) := by
  intro s t h
  have hl : (Word.symbols s).length = (Word.symbols t).length := by simp
  apply Word.symbols_injective
  refine fixed_length_injective length_bits bits_injective hl (read_injective ?_ ?_)
  · rw [length_encoded length_bits, length_encoded length_bits, hl]
  · rw [read, read, ← product_symbols, ← product_symbols, mulVec_single_one, mulVec_single_one]
    exact h

end QuaternionWord

/-- One coordinate of an injective product has a large range. -/
theorem coordinate_range {α ι T : Type} [Fintype α] [Fintype ι] [Nonempty ι] [DecidableEq T]
    {f : α → ι → T} (hf : Function.Injective f) :
    ∃ i, Fintype.card α ≤ (univ.image (fun x => f x i)).card ^ Fintype.card ι := by
  let A := fun i => univ.image fun x => f x i
  let g : α → ∀ i, ↥(A i) := fun x i => ⟨f x i,mem_image_of_mem _ (mem_univ x)⟩
  have hg : Function.Injective g := by
    intro x y he
    exact hf (funext fun i => congrArg Subtype.val (congrFun he i))
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (A i).card) univ_nonempty
  refine ⟨i,(Fintype.card_le_of_injective g hg).trans ?_⟩
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_coe]
  refine (Finset.prod_le_prod (fun j hj => hi j hj)).trans_eq ?_
  rw [prod_const,card_univ]

end ConnectedDS
