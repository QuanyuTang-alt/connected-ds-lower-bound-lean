module

public import ConnectedDS.FixedCount
public import ConnectedDS.GraphUnits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Equiv
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Orbit
variable {I : Type} [Fintype I] [DecidableEq I] {n r L w : ℕ}

@[expose] def pick (H G : SimpleGraph I) : Perm I :=
  if h : Nonempty (G ≃g H) then h.some.toEquiv else Equiv.refl _

@[expose] def mapped (G : SimpleGraph I) (e : Perm I) : G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

@[expose] def stabilizer (z : SimpleGraph I × Perm I) :=
  (z.1.comap z.2,z.2.trans (pick (z.1.comap z.2) z.1))

omit [Fintype I] [DecidableEq I] in
theorem stabilizer_fixed (G : SimpleGraph I) (e : Perm I) :
    Fixed (G.comap e) (e.trans (pick (G.comap e) G)) := by
  have h : Nonempty (G ≃g G.comap e) := ⟨(mapped G e).symm⟩
  rw [pick,dite_eq_left h]
  intro i j
  exact h.some.map_rel_iff.symm

theorem stabilizer_card {R U : Finset (SimpleGraph I)} (h : R ⊆ U)
    (hc : ∀ G ∈ U, ∀ H, Nonempty (G ≃g H) → H ∈ U)
    (hi : ∀ G ∈ R, ∀ H ∈ R, Nonempty (G ≃g H) → G = H) :
    R.card * Fintype.card (Perm I) ≤ (fixedPairs U).card := by
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn stabilizer
  · rintro ⟨G,e⟩ hG
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨hc G (h (mem_product.mp hG).1) _ ⟨(mapped G e).symm⟩,mem_univ _⟩,stabilizer_fixed G e⟩
  · rintro ⟨G,e⟩ hG ⟨H,f⟩ hH he
    have he' : G.comap e = H.comap f := congrArg Prod.fst he
    have h1 : Nonempty (G ≃g H) := by
      have h2 := mapped G e
      rw [he'] at h2
      exact ⟨h2.symm.trans (mapped H f)⟩
    obtain rfl := hi G (mem_product.mp hG).1 H (mem_product.mp hH).1 h1
    have h2 : e.trans (pick (G.comap e) G) = f.trans (pick (G.comap f) G) :=
      congrArg Prod.snd he
    rw [he'] at h2
    exact Prod.ext rfl (Equiv.ext (fun i => (pick (G.comap f) G).injective
      (congrArg (fun g : Perm I => g i) h2)))

theorem core_reps (hn : n ≤ 2^L) (hu : 2^n.choose 2 ≤ (unitSet n).card * 2^w)
    (hr : L*n+w ≤ r*(n-2*r)) :
    ∃ R ⊆ unitSet n, (∀ G ∈ unitSet n, ∃ H ∈ R, Nonempty (H ≃g G)) ∧
      R.card * n.factorial ≤ (unitSet n).card * 2^(n+L*(3*r)+1) := by
  obtain ⟨R,hR,ha,hi⟩ := representatives (unitSet n) (iso _)
  refine ⟨R,hR,ha,?_⟩
  have hc (G) (hG : G ∈ unitSet n) (H : SimpleGraph (Fin n)) (e : Nonempty (G ≃g H)) :
      H ∈ unitSet n :=
    mem_filter.mpr ⟨mem_univ _,Border.Units.map e.some (mem_filter.mp hG).2⟩
  have h1 := stabilizer_card hR hc hi
  rw [Fintype.card_perm,Fintype.card_fin] at h1
  have h2 := fixed_count (U := unitSet n) (L := L) (w := w) (r := r)
    (by simpa using hn) (by simpa using hu) (by simpa using hr)
  rw [Fintype.card_fin] at h2
  exact h1.trans h2

end Orbit
end ConnectedDS
