module

public import ConnectedDS.ChainCost
public import ConnectedDS.PoleOutput
public import ConnectedDS.RarePairs
public import ConnectedDS.Numerators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly
open Affine
variable {N k j r g d B p : ℕ}

/-- Uniformity in both lists, including the large affine coefficient. -/
theorem contact_bound (hn : 256 ≤ N) (hg : g ≤ N) (hl : 5^j ≤ N)
    (u : Word g d B) (hs : 200*((Word.rows u).length + r + 1) ≤ N) :
    (contact (Word.rows u) j r).Bound N ((N : ℝ)^N) := by
  have hu : 1 ≤ N := by omega
  let s := Word.rows u
  have h0 := word_cost hn hg u (s := s) (fun _ ha => ha)
  have h1 := word_cost hn hg u (s := s.tail) (fun _ ha => List.mem_of_mem_tail ha)
  have h2 := word_cost hn hg u (s := s.tail.tail)
    (fun _ ha => List.mem_of_mem_tail (List.mem_of_mem_tail ha))
  have hd := h0.mul h1
  have hv := (h1.pow 2).add (h0.mul h2) (by omega)
  have hc := small_const hn (by decide : |(2 : ℤ)| ≤ 256)
  obtain ⟨hq,hp⟩ := layers_cost hn hl r
  have hb := ((small_const hn (by decide : |(256 : ℤ)| ≤ 256)).mul (tau_cost hn)).mul hq
  have hf := ((U_cost hn).mul (T_cost hn)).mul
    ((hv.mul hq).add (hd.mul (hc.mul hp)) (by omega))
  have hj := ((U_cost hn).mul hc).mul ((T_cost hn).pow (2*r))
  change 200*(s.length + r + 1) ≤ N at hs
  refine ⟨(hd.mul hb).mono hu ?_, hf.mono hu ?_, (hd.mul hj).mono hu ?_⟩ <;>
    simp only [List.length_tail] <;> omega

theorem contact_rare [Fact p.Prime] (hp : 16 < p) (hg : g ≤ p)
    (hn : 1 ≤ window N) (hs : 2 * (k : ℝ) ≤ √(log N))
    (hα : window N^100 ≤ (Fintype.card (Word g d B) : ℝ)) :
    RareDivisors (fun u : Word g d B => (contact (Word.rows u) j r).D) p
      (k*N) (1 / window N^6) :=
  rare_pairs (f := fun u => K (Word.rows u)) (g := fun u => K (Word.rows u).tail)
    k hn hs hα (fun _ => (monic_K _).map _) (fun _ => (monic_K _).map _)
    (Word.decode_rows hp hg)

end PathPoly
end ConnectedDS
