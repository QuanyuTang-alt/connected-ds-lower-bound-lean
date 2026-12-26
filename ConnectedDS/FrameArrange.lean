module

public import ConnectedDS.FrameMatching
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

namespace Pads
variable {X I K J W W' : Type}
variable {P : Marked (X ⊕ I) (K ⊕ J)} {Q : Marked W (Key K J)} {e : Space X I ≃ W}
  [Fintype X] [Fintype I] [Fintype W]

open Input

@[expose] def nameSpace (x : X ≃ Fin n) (i : I ≃ Fin r) : Space X I ≃ Vertex (Fin n) r :=
  Equiv.sumCongr (Equiv.sumCongr x i) (Equiv.sumCongr i i)

omit [Fintype X] [Fintype I] in
theorem level_range (x : X ≃ Fin n) (i : I ≃ Fin r) (j : Fin 3) (v : Space X I) :
    nameSpace x i v ∈ Set.range (Input.tag j) ↔ v ∈ Set.range (level j) := by
  have he (k : I) : nameSpace x i (level (X := X) j k) = Input.tag j (i k) := by
    fin_cases j <;> rfl
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,rfl⟩ := i.surjective k
    exact ⟨t,(nameSpace x i).injective ((he t).trans h)⟩
  · rintro ⟨k,rfl⟩;exact ⟨_,(he k).symm⟩

theorem arrange {Y : Marked W' (Key K J)} [Fintype W'] [DecidableEq W']
    (h : Frame P Q e) (hc : Fintype.card W' = Fintype.card W)
    (hm : EqualMoments Q Y 2) (hu : Border.Units (Y.graph.adjMatrix ℤ)) :
    ∃ (P' : Marked (X ⊕ I) (K ⊕ J)) (e' : Space X I ≃ W'), Frame P' Y e' := by
  let A := Y.sets (pin 0)
  let B := Y.sets (pin 1)
  let C := Y.sets (pin 2)
  have m := h.matching
  have hy : Matching Y.graph A B C (Fintype.card I) :=
    ⟨hm.disjoint m.ab,hm.disjoint m.ac,hm.disjoint m.bc,
      (hm.card _).symm.trans m.a,(hm.card _).symm.trans m.b,(hm.card _).symm.trans m.c,
      hm.image (i := pin 0) (j := pin 1) m.first,
      hm.add (i := pin 1) (j := pin 0) (k := pin 2) m.second⟩
  obtain ⟨f,hf⟩ := hy.arrange (n := Fintype.card X) hu (by
    rw [hc,← Fintype.card_congr e]
    simp only [Space,Fintype.card_sum];omega)
  let x := Fintype.equivFin X
  let i := Fintype.equivFin I
  let g := (nameSpace x i).trans f
  let P' : Marked (X ⊕ I) (K ⊕ J) :=
    ⟨Y.graph.comap (g ∘ Sum.inl),fun k => (g ∘ Sum.inl) ⁻¹' Y.sets (old k)⟩

  have hl (j : Fin 3) (v : Space X I) : g v ∈ Y.sets (pin j) ↔ v ∈ Set.range (level j) := by
    rw [← level_range x i]
    fin_cases j
    · exact (hf.a _).symm
    · exact (hf.b _).symm
    · exact (hf.c _).symm
  refine ⟨P',g,fun _ _ => Iff.rfl,?_,?_,hl,?_⟩
  · intro k v
    change Y.graph.Adj (f (endpt (i k))) (f (nameSpace x i v)) ↔ _
    rw [hf.tip]
    exact ((nameSpace x i).injective.eq_iff (a := v) (b := mid k))
  · intro k v
    change Y.graph.Adj (f (Input.mid (i k))) (f (nameSpace x i v)) ↔ _
    rw [hf.middle]
    exact or_congr ((nameSpace x i).injective.eq_iff (a := v) (b := tip k))
      ((nameSpace x i).injective.eq_iff (a := v) (b := root k))
  · rintro k (v|v)
    · simp [P']
    · have hv : ∃ j : Fin 3, j ≠ 2 ∧ g (.inr v) ∈ Y.sets (pin j) := by
        cases v with
        | inl a => exact ⟨1,by decide,(hl _ _).mpr ⟨a,rfl⟩⟩
        | inr a => exact ⟨0,by decide,(hl _ _).mpr ⟨a,rfl⟩⟩
      obtain ⟨j,hj,hv⟩ := hv
      have hn := Set.disjoint_right.mp (hm.disjoint (h.disjoint k j hj)) hv
      simp [hn]

end Pads

end Cells
end ConnectedDS
