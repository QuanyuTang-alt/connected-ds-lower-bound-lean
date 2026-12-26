module

public import ConnectedDS.DialNodes
public import ConnectedDS.DialDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {K : Type} [Fintype K] [DecidableEq K] {x n : ℝ}
namespace Dial
variable {p : Spot K → ℕ} {α : Spot K → ℝ} {i j : K} {a b : Row K}

theorem separated_field {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    {p : L × K → ℕ} {α : L × K → ℝ} (a : L) {i j : K} (hj : j ≠ i) :
    fieldAt p α (a,i) j = weight (α (a,i)) (p (a,j)) +
      ∑ b ∈ univ.erase a, packet p Prod.snd j (α (a,i)) b := by
  let G (l : L × K) := if j = l.2 then weight (α (a,i)) (p l) else 0
  have hh : ∑ l, G l = ∑ b, packet p Prod.snd j (α (a,i)) b := Fintype.sum_prod_type G
  rw [← add_sum_erase univ G (mem_univ (a,i)),← add_sum_erase univ _ (mem_univ a),
    show G (a,i) = 0 from ite_eq_right hj,zero_add] at hh
  refine hh.trans ?_
  simp [packet]

theorem near_field {g t P d : ℝ} {y z : ℕ} (hp : 0 < P) (ht : P ≤ t)
    (hg : 2 ≤ g) (hd : 7 ≤ |d|)
    (he : (y:ℝ)-z = g*d) (hr : |t-y| ≤ 2) :
    |g*weight t z - d⁻¹| ≤ 2/g+g/P := by
  have hg' : 0 < g := by linarith
  have hn : d ≠ 0 := abs_pos.mp (by linarith)
  have hu : g ≤ |t-z| := by
    have hw := abs_sub_abs_le_abs_sub ((y:ℝ)-z) (t-z)
    rw [show (y:ℝ)-z-(t-z) = -(t-y) by ring,abs_neg,he,abs_mul,abs_of_pos hg'] at hw
    linarith [mul_le_mul_of_nonneg_left hd hg'.le]
  have hz := abs_pos.mp (hg'.trans_le hu)
  have hx : |g/(t-z) - d⁻¹| ≤ 2/g := by
    rw [show g/(t-z)-d⁻¹ = -(t-y)/((t-z)*d) by field_simp;linarith,abs_div,abs_neg,abs_mul]
    exact div_le_div₀ (by norm_num) hr hg' (hu.trans (le_mul_of_one_le_right
      (abs_nonneg _) (by linarith)))
  rw [weight,mul_sub, mul_one_div,mul_one_div,sub_right_comm]
  apply (abs_sub _ _).trans
  rw [abs_of_pos (div_pos hg' (hp.trans_le ht))]
  exact add_le_add hx (div_le_div_of_nonneg_left hg'.le hp ht)

namespace Sync
variable (s : Sync p α x n)
include s

theorem field (k : Fin 51) {b : Option K} (hb : b ≠ some i) (hj : j ≠ i) :
    |x^1680 * fieldAt p α (sample b k,i) j - theta i b j| ≤ (x^14)⁻¹ := by
  have h := s.high
  have hx := h.pos
  let a := sample b k
  have ha : theta i b j = (delta i b j)⁻¹ := by simp [theta,hb]
  have hh := near_field (h.dn 1950).ge (s.floor (a,i)) (h.le (h.c 2) (h.dn 1680))
    (hand_apart b hj) (s.toClock.row_gap a i j) (by
      rw [abs_le];constructor <;> linarith [(s.fine (a,i)).1,(s.fine (a,i)).2])
  have hd := s.separate.distant Prod.snd j a i
  have h1 := h.plus ((h.c 2).div (h.dn 1680)) ((h.up 1680).div (h.dn 1950))
  have h2 := (h.up 1680).mul (s.params.uk.mul ((h.c 2).div ((h.dn 1710).div (h.c 4))))
  rw [ha,separated_field _ hj,mul_add,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (h.dn 1680).ge]
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hd (h.up 1680).ge)).trans
    (h.le (h.plus h1 h2) (h.negd 14))

theorem grid :
    Grid p α (x^1950) (x^1680) ((x^14)⁻¹) (x^3) (spacing x (Fintype.card K)) theta := by
  exact ⟨s.toClock.directions,s.window,s.distinct,fun i b hb => ⟨sample b,s.nodes b i,
    fun l _ => s.cover l _,fun k _ hj => s.field k hb hj⟩⟩

end Sync

theorem Clock.ready (c : Clock p x) (hl : x^2000 ≤ n) (hu : n ≤ x^2001) :
    Ready p n (x^1030) (x^2) := by
  have s := c.sizes hl hu
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,theta,
    s.setup c.far c.low (fun l => by linarith only [c.high_size l]) c.paired,
    s.calibration,fun α ha => ?_⟩
  have hc : Sync p α x n := ⟨c,ha,s⟩
  exact ⟨⟨_,_,hc.separate⟩,⟨_,_,hc.ordered⟩,hc.grid⟩

end Dial

end Reader
end ConnectedDS
