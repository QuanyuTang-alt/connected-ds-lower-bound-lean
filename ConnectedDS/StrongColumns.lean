module

public import ConnectedDS.ProjectedVectors
public import ConnectedDS.ForcedRec
public import ConnectedDS.Unforced
public import ConnectedDS.PolyRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
open Walks Chance
variable {I J F K : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Field F] [Field K] {d b q p : ℕ}

@[expose] def Sparse (x : I → K) (b : ℕ) :=
  ∃ T : Finset I, T.card ≤ b ∧ ∀ i ∉ T, x i = 0

/-- Conditions involving only the original block and the rectangular array,
independent of the later principal blocks on the centres. -/
@[expose] def Sees (W : Matrix I I K) (V : J → I → K) (S : Finset J) (d : ℕ) :=
  ∀ P : K[X], P.natDegree ≤ d → P ≠ 0 → ∀ x : I → K, aeval W P *ᵥ x = 0 →
    (∀ j ∈ S, V j ⬝ᵥ x = 0) → x = 0

@[expose] def Free (W : Matrix I I K) (V : J → I → K) (d b : ℕ) :=
  ∀ (P : K[X]) (R : J → K[X]), P.natDegree ≤ d → (∀ k, (R k).natDegree ≤ d) →
    ∀ x : I → K, Sparse x b → aeval W P *ᵥ x + combination W V R = 0 → ∀ j, R j = 0

variable {W : Matrix I I ℤ} {V : J → I → ℤ} {S : Finset J} {t : F}
  {u : I → F} {z : J → F}

omit [Fintype J] in
theorem unforced_zero [Algebra K F]
    (h : Sees (Walks.liftM K W) (fun j => liftV K (V j)) S d)
    (he : t • u = Walks.liftM F W *ᵥ u) (hx : Few u d)
    (hv : ∀ j ∈ S, liftV F (V j) ⬝ᵥ u = 0) : u = 0 := by
  funext i
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero K (show u i ≠ 0 from hn)
  have hh (n : ℕ) : proj f t u (n+1) = Walks.liftM K W *ᵥ proj f t u n := by
    rw [← project_mul,← he]
    ext j
    simp [proj,pow_succ,mul_assoc]
  obtain ⟨P,hP,h0,hk⟩ := unforced hh hx (fun n => ⟨fun a => f (t^n*a),rfl⟩)
  have hz := h P hP h0 _ hk (fun j hj => project_dot f (hv j hj) t)
  exact hf (by simpa [proj] using congrFun hz i)

theorem forced_zero [Fact p.Prime] [Algebra (ZMod p) F]
    (h : Free (Walks.liftM (ZMod p) W) (fun j => liftV (ZMod p) (V j)) (q+1+d) b)
    (he : t • u = Walks.liftM F W *ᵥ u + ∑ j, z j • liftV F (V j))
    (hx : Few u d) (ht : t ∉ low F q)
    {H : AddSubgroup F} {U : Finset F} (hu : U.card ≤ q) (hh : ∀ x ∈ H, x ∈ U)
    (hs : ∃ T : Finset I, T.card ≤ b ∧ ∀ i ∉ T, u i ∈ H) : z = 0 := by
  funext j
  by_contra hn
  obtain ⟨c,f,hc,hf,hz⟩ := separate_subgroup (p := p) hu hh ht (show z j ≠ 0 from hn)
  obtain ⟨P,R,hp,hr,ha,hk⟩ := forced_dependence (projected f he) (c := c) (j := j) hz hx
    (fun n => ⟨fun a => f (t^n*a),rfl⟩)
  apply ha
  refine h P R (by omega) (fun k => by have := hr k;omega) (proj f t u 0) ?_ hk j
  obtain ⟨T,hT,hx⟩ := hs
  exact ⟨T,hT,fun i hi => by simpa [proj] using hf (u i) (hx i hi)⟩

@[expose] def sep (q : ℕ) := 4*q^4
@[expose] def size (q : ℕ) := q+sep q
@[expose] def order (q : ℕ) := q+1+size q

structure Strong (W : Matrix I I ℤ) (V : J → I → ℤ) (S : Finset J) (q : ℕ) : Prop where
  sees : ∀ (p : ℕ) [Fact p.Prime], p ≤ q →
    Sees (Walks.liftM (ZMod p) W) (fun j => liftV (ZMod p) (V j)) S (size q)
  free : ∀ (p : ℕ) [Fact p.Prime], p ≤ q →
    Free (Walks.liftM (ZMod p) W) (fun j => liftV (ZMod p) (V j)) (order q) (sep q)

end Krylov
end ConnectedDS
