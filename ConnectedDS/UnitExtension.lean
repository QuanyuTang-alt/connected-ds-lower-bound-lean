module

public import ConnectedDS.UnitBottom
public import ConnectedDS.Enlarge
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} {a b n : ℕ}

theorem estimates (hb : 1 ≤ b) (hn : a+10 ≤ n) :
    b ≤ (n^2)*b ∧ a*b ≤ (n^2)*b ∧ a*(a*b)+8 ≤ (n^2)*b := by
  have h0 : 0 < n := by omega
  have h : a^2 + 8 ≤ n^2 := by nlinarith
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity), Nat.mul_le_mul_right _ (by nlinarith),?_⟩
  have ht := Nat.mul_le_mul_right b h
  rw [add_mul,sq a,mul_assoc] at ht
  omega

theorem final_pair (hn : Fintype.card I + 10 ≤ n) (hb : 1 ≤ b) (hA : Bounded A b)
    (hs : Aᵀ = A) (ho : Odd (modulus A)) (hm : MaxNull A 1) :
    ∃ M : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℤ, Adds A M ∧ Bounded M (n^2*b) ∧ |M.det| = 1 := by
  have hne : A.det ≠ 0 := by
    have := modulus_odd.mp ho
    intro h; simp [h] at this
  obtain ⟨x,hx,he,_⟩ := good_exists hs ho
  obtain ⟨H,z,ht⟩ := tiny_exists ho (hx.pairing_unit hs hne hm)
  obtain ⟨Z,hz,hz',hd⟩ := lift_two hne hs he ht
  obtain ⟨D,hD⟩ := bottom_exists hd
  refine ⟨grow A Z D,adds_grow hs hz' (bottom_parity ho hz' ht.parity hD)
    (bottom_symm hne hs ht.symm hD),?_,unit_grow hne ht.det hD⟩
  obtain ⟨h1,h2,h3⟩ := estimates hb hn
  exact bounded_grow hA (fun i j => (hz j).bound hne hA i) (bottom_bound hne hA hz ht.size hD)
    h1 h2 h3

/-- Reduce the maximum modular nullity, then complete using an integral
binary form. No bound on the initial determinant is needed. -/
theorem unit_extension (hn : Fintype.card I + a + 10 ≤ n) (hb : 1 ≤ b) (hA : Bounded A b)
    (hs : Aᵀ = A) (ho : Odd (modulus A)) (hm : MaxNull A (a+1)) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (M : Matrix (I ⊕ J) (I ⊕ J) ℤ),
      Fintype.card J = a+2 ∧ Adds A M ∧ Bounded M ((n^2)^(a+1)*b) ∧ |M.det| = 1 := by
  induction a generalizing I b with
  | zero =>
    obtain ⟨M,h,hb',hd⟩ := final_pair (n := n) (by omega) hb hA hs ho hm
    exact ⟨Fin 2,inferInstance,inferInstance,M,Fintype.card_fin _,h,by simpa,hd⟩
  | succ a ih =>
    obtain ⟨x,hx,he,ht⟩ := good_exists hs ho
    have hne : A.det ≠ 0 := by
      have := modulus_odd.mp ho
      intro h; simp [h] at this
    have ha := adds_one hs he
    obtain ⟨h1,h2,_⟩ := estimates hb (show Fintype.card I+10 ≤ n by omega)
    have hM : Bounded (oneMore A x 1) (n^2*b) :=
      bounded_grow hA (fun i _ => ht.bound hne hA i)
        (c := 1) (fun _ _ => by simp) h1 h2 (hb.trans h1)
    obtain ⟨J,fj,dj,M,hj,h,hb',hd⟩ := ih (I := I ⊕ Unit)
      (by rw [Fintype.card_sum,Fintype.card_unit];omega) (hb.trans h1)
      hM ha.symm (grow_odd ho he) (hx.improve hs (by omega) hm)
    let _ := fj
    let _ := dj
    let e := (Equiv.sumAssoc I Unit J).symm
    refine ⟨Unit ⊕ J,inferInstance,inferInstance,M.submatrix e e,by simp [hj];omega,
      ha.combine h e rfl,?_,by rw [det_submatrix_equiv_self,hd]⟩
    rw [pow_succ _ (a+1),mul_assoc]
    exact fun i j => hb' (e i) (e j)

end Border
end ConnectedDS
