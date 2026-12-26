module

public import ConnectedDS.MatchRow
public import ConnectedDS.Place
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
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

abbrev solo (M : Comparison T a P d Q) (j : Fin B) (z : Solo) := M.place (j,.inl z)
abbrev pos (M : Comparison T a P d Q) (j : Fin B) (r : R) (p : Label) :=
  M.place (j,.inr (r,p))

theorem loc_solo (j : Fin B) (z : Solo) : M.Located (M.solo j z) j (.inl z) := M.loc _
theorem loc_pos (j : Fin B) (r : R) (p : Label) :
    M.Located (M.pos j r p) j (.inr (r,p)) := M.loc _

theorem on_solo (w : W) (z : Solo) :
    (Q.adj *ᵥ M.probe (role (.inl z))) w = ∑ j, Q.adj w (M.solo j z) := by
  rw [M.against (role_static _),role_box,dot_box]
  simp [solo]

theorem on_flat (w : W) (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    (Q.adj *ᵥ M.probe (flat r f)) w =
      ∑ j, (fun p => Q.adj w (M.pos j r p)) ⬝ᵥ f := by
  rw [M.against (flat_static _ hf),flat,slab,dot_sheet]
  simp [pos,dotProduct]

theorem on_road (j k : Fin B) (z t : Solo) :
    Q.adj (M.solo j z) (M.solo k t) = road z t j k := by
  have h := M.pull_solo (M.loc_solo j z) t
  rw [T.whole_top,M.on_solo] at h
  obtain ⟨b,c,hbc⟩ := road_step (B := B) z t
  have hu (l : Fin B)
      (hh : Q.adj (M.solo j z) (M.solo l t) ≠ 0 ∨ road z t j l ≠ 0) :
      j.val + b.toNat = l.val + c.toNat := by
    rcases hh with he|he
    · have hj : M.addr (.inl z) (M.solo j z) = j.val := (M.loc_solo j z).whereAt
      have hl : M.addr (.inl t) (M.solo l t) = l.val := (M.loc_solo l t).whereAt
      have hp := M.solo_step (s := z) (t := t) (M.loc_solo j z).has (M.loc_solo l t).has
        ((adj_binary _ _ _).resolve_left he) b c hbc
      rw [hj,hl] at hp
      exact_mod_cast hp
    · exact hbc _ _ he
  exact match_row h (fun u v h1 h2 =>
    Fin.ext (Nat.add_right_cancel ((hu u h1).symm.trans (hu v h2)))) k

theorem on_join (j k : Fin B) (z : Solo) (r : R) (p : Label) :
    Q.adj (M.solo j z) (M.pos k r p) = delta j k * joiner z p := by
  have h (f : Label → ℝ) (hf : spin ⬝ᵥ f = 0) :
      (∑ t, (fun q => Q.adj (M.solo j z) (M.pos t r q)) ⬝ᵥ f) = joiner z ⬝ᵥ f := by
    rw [← M.on_flat _ _ hf,M.solo_flat (M.loc_solo j z) r hf]
  refine match_single (i := j) h (fun _ _ => adj_binary _ _ _) (joiner_binary z)
    (by rw [joiner_spin];norm_num) ?_ k p
  intro t q hh
  have he := M.cell_step (s := z) (r := r) (M.loc_solo j z).has (M.loc_pos t r q).has
    ((adj_binary _ _ _).resolve_left hh)
  exact Fin.ext (Nat.cast_injective (((M.loc_pos t r q).whereAt).symm.trans
    (he.symm.trans (M.loc_solo j z).whereAt)))

theorem on_outside {w : W} (hw : M.Outside w) (k : Fin B) (z : Solo) :
    Q.adj w (M.solo k z) = 0 := by
  by_contra h
  exact M.positive_edge (v := w) (w := M.solo k z) (t := .inl z)
    ((adj_binary _ _ _).resolve_left h) (M.loc_solo k z).has (M.outside_solo hw z)

end Comparison

end Cells
end ConnectedDS
