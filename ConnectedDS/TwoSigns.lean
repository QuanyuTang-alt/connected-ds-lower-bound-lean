module

public import ConnectedDS.Orient
public import ConnectedDS.SignsAlign
public import ConnectedDS.UnitExtension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B : Matrix I I ℤ} {M N : Matrix (I ⊕ J) (I ⊕ J) ℤ} {a b n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem prescriptions (hb : 1 ≤ b) (h : Adds A M) (h' : Adds B N)
    (hM : Bounded M b) (hN : Bounded N b)
    (he : ∀ j : J, (M (.inr j) (.inr j)+1)/2 % 2 = (N (.inr j) (.inr j)+1)/2 % 2) :
    ∃ C D : Matrix (I ⊕ J) J ℤ, Bounded C b ∧ Bounded D b ∧ patch A (C-D) = M ∧
      patch B (C+D) = N := by
  have hh (i j) : orient M i j % 2 = orient N i j % 2 := by
    by_cases hi : i = Sum.inr j
    · subst i; simpa [orient] using he j
    obtain ⟨x,hx⟩ := orient_even h i j hi
    obtain ⟨y,hy⟩ := orient_even h' i j hi
    omega
  let C := Matrix.of fun i j => (orient M i j + orient N i j)/2
  let D := Matrix.of fun i j => (orient N i j - orient M i j)/2
  have h1 i j := abs_le.mp (orient_bound hM hb i j)
  have h2 i j := abs_le.mp (orient_bound hN hb i j)
  refine ⟨C,D,?_,?_,?_,?_⟩
  · intro i j
    rw [abs_le]
    simp only [C,of_apply]
    have := h1 i j
    have := h2 i j
    constructor <;> omega
  · intro i j
    rw [abs_le]
    simp only [D,of_apply]
    have := h1 i j
    have := h2 i j
    constructor <;> omega
  · have ht : C-D = orient M := by
      ext i j; simp only [C,D,Matrix.sub_apply,of_apply];have := hh i j;omega
    rw [ht,patch_orient h]
  · have ht : C+D = orient N := by
      ext i j; simp only [C,D,Matrix.add_apply,of_apply];have := hh i j;omega
    rw [ht,patch_orient h']

/-- Simultaneous prescriptions for both signs with exact sizes. -/
theorem two_signs (hn : Fintype.card I + a + 10 ≤ n) (hb : 1 ≤ b)
    (hA : Bounded A b) (hB : Bounded B b)
    (hs : Aᵀ = A) (hs' : Bᵀ = B) (ho : Odd (modulus A)) (ho' : Odd (modulus B))
    (hm : MaxNull A (a+1)) (hm' : MaxNull B (a+1)) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (C D : Matrix (I ⊕ J) J ℤ),
      Fintype.card J = 2*(a+2) ∧ Bounded C ((n^2)^(a+1)*b) ∧ Bounded D ((n^2)^(a+1)*b) ∧
      |(patch A (C-D)).det| = 1 ∧ |(patch B (C+D)).det| = 1 := by
  obtain ⟨U,fu,du,P,hu,hp,hp',hp₁⟩ := unit_extension hn hb hA hs ho hm
  obtain ⟨V,fv,dv,Q,hv,hq,hq',hq₁⟩ := unit_extension hn hb hB hs' ho' hm'
  let _ := fu
  let _ := fv
  let _ := du
  let _ := dv
  have h0 : 0 < n := by omega
  have hl : 1 ≤ (n^2)^(a+1)*b := by exact Nat.mul_pos (by positivity) hb
  obtain ⟨M,N,⟨h,hM,hm⟩,⟨h',hN,hn⟩,he⟩ := align hl hp hp' hp₁ hq hq' hq₁
  obtain ⟨C,D,hc,hd,h₁,h₂⟩ := prescriptions hl h h' hM hN he
  exact ⟨U ⊕ V,inferInstance,inferInstance,C,D,by rw [Fintype.card_sum,hu,hv,two_mul],
    hc,hd,by rw [h₁,hm],by rw [h₂,hn]⟩

end Border
end ConnectedDS
