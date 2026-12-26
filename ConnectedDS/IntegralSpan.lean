module

public import ConnectedDS.FullMinor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Submodule.IsPrincipal
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I J K : Type} [Fintype I] [DecidableEq I]

theorem integer_unit {S : Ideal ℤ}
    (h : ∀ p : ℕ, p.Prime → ∃ d ∈ S, ¬(p:ℤ) ∣ d) : (1:ℤ) ∈ S := by
  let g := generator S
  have hu : g.natAbs = 1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨d,hS,hp'⟩ := h p hp
    apply hp'
    apply dvd_trans _ ((mem_iff_generator_dvd S).mp hS)
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hd
  rw [mem_iff_generator_dvd,← Int.natAbs_dvd_natAbs]
  change g.natAbs ∣ _
  rw [hu]
  exact one_dvd _

theorem det_span (v : J → I → ℤ) (f : I → J) (x : I → ℤ) :
    (square v f).det • x ∈ Submodule.span ℤ (Set.range v) := by
  let A := square v f
  have h : A.det • x ∈ LinearMap.range A.mulVecLin := by
    refine ⟨A.adjugate *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  rw [range_mulVecLin] at h
  exact Submodule.span_mono (show Set.range A.col ⊆ Set.range v from by
    rintro _ ⟨j,rfl⟩
    exact ⟨f j,rfl⟩) h

theorem integral_span {v : J → I → ℤ}
    (h : ∀ p : ℕ, p.Prime → ∃ f : I → J, ¬(p:ℤ) ∣ (square v f).det)
    (x : I → ℤ) : x ∈ Submodule.span ℤ (Set.range v) := by
  let S : Ideal ℤ := (Submodule.span ℤ (Set.range v)).comap
    (LinearMap.toSpanSingleton ℤ (I → ℤ) x)
  have hs : (1:ℤ) ∈ S := by
    apply integer_unit
    intro p hp
    obtain ⟨f,hf⟩ := h p hp
    exact ⟨_,det_span v f x,hf⟩
  change (1:ℤ) • x ∈ Submodule.span ℤ (Set.range v) at hs
  rwa [one_smul] at hs

theorem generates_of_span {v : J → I → ℤ} {w : K → I → ℤ} (hw : Set.range w ⊆ Set.range v)
    (h : ∀ p : ℕ, p.Prime → ∃ f : I → K, ¬(p:ℤ) ∣ (square w f).det) :
    Generates v := by
  intro i
  have hi := Submodule.span_mono hw (integral_span h (Pi.single i 1))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hi
  refine ⟨c.support,c,hc.trans ?_⟩
  funext j
  by_cases he : j = i <;> simp [he]

end Walks
end ConnectedDS
