module

public import ConnectedDS.CellLetters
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

theorem known_row (j : Fin B) (r : R) (p : Label) (s : R)
    (f : Label → ℝ) (hf : spin ⬝ᵥ f = 0) :
    ∑ k, (fun q => Q.adj (M.pos j r p) (M.pos k s q)) ⬝ᵥ f =
      ∑ k, T.cell M.guess (j,r) (k,s) p ⬝ᵥ f := by
  let x : Site B R := (j,.inr (r,p))
  have hh : M.probe (T.net a *ᵥ flat s f) (M.place x) = (T.net M.guess *ᵥ flat s f) x :=
    T.compare_expansion (a := a) (b := M.guess) (U := M.seeing (M.place x))
      (V := LinearMap.proj x) (fun _ h => M.visit h x) (fun t l i => M.read_wave t l i x) s hf
  rw [← M.on_flat _ _ hf,M.pull_flat s hf,Pi.add_apply,Pi.smul_apply,
    M.outside_zero (M.loc_pos j r p).has,smul_zero,zero_add]
  refine hh.trans ?_
  rw [flat,slab,mulVec,dot_sheet]
  simp only [Pi.one_apply,one_mul];rfl

omit [Fintype R] in
theorem interaction (T : Board B R K L D) (r s : R) :
    ∃ b c : Bool, ∀ (a : Fin B → L) j k p q,
      T.cell a (j,r) (k,s) p q ≠ 0 → j.val + b.toNat = k.val + c.toNat := by
  by_cases h : T.mobile r s = true
  · refine ⟨false,false,fun a j k p q hh => ?_⟩
    by_cases he : j = k
    · rw [he]
    · simp [Board.cell,h,delta,he] at hh
  · obtain ⟨b,c,hbc⟩ := T.step r s
    refine ⟨b,c,fun a j k p q hh => hbc j k ?_⟩
    intro he; simp [Board.cell,h,he,block_absent] at hh

omit [Fintype R] in
theorem cell_bound (T : Board B R K L D) (a : Fin B → L) (x y : Position B R)
    (p : Label) : |T.cell a x y p ⬝ᵥ spin| < 8 := by
  have hs : SignValue (T.signed a x y) := by
    rw [Board.signed]
    split
    · apply SignValue.mul _ (T.va _ _ _)
      rcases delta_binary x.1 y.1 with e|e <;> simp [e,SignValue]
    · exact T.fx _ _ _ _
  rw [T.cell_dot]
  rcases hs with e|e|e <;> rcases spin_cases p with hp|hp <;> norm_num [e,hp]

theorem on_cell (j k : Fin B) (r s : R) (p q : Label) :
    Q.adj (M.pos j r p) (M.pos k s q) = T.cell M.guess (j,r) (k,s) p q := by
  obtain ⟨b,c,hbc⟩ := interaction T r s
  refine congrFun (match_dot (P := fun l => j.val + b.toNat = l.val + c.toNat)
    (M.known_row j r p s) (fun l z => adj_binary _ _ _) (fun l z => T.cell_binary _ _ _ _ _)
    (fun l => cell_bound _ _ _ _ _) (fun u v hu hv =>
      Fin.ext (Nat.add_right_cancel (hu.symm.trans hv))) ?_ (fun l z => hbc _ _ _ _ _) k) q
  intro l z he
  have hg := M.step (s := .inr r) (t := .inr s) (M.loc_pos j r p).has (M.loc_pos l s z).has
    ((adj_binary _ _ _).resolve_left he) b c (by
      rintro m n (t|⟨t,p⟩) (u|⟨u,q⟩) ht hu <;> simp [kind] at ht hu
      subst t u
      exact hbc a m n p q)
  have hj : M.addr (.inr r) (M.pos j r p) = j.val := (M.loc_pos j r p).whereAt
  have hl : M.addr (.inr s) (M.pos l s z) = l.val := (M.loc_pos l s z).whereAt
  rw [hj,hl] at hg
  exact_mod_cast hg

theorem net_equal (x y : Site B R) :
    Q.adj (M.place x) (M.place y) = T.net M.guess x y := by
  rcases x with ⟨j,z|⟨r,p⟩⟩ <;> rcases y with ⟨k,t|⟨s,q⟩⟩
  · exact M.on_road _ _ _ _
  · exact M.on_join _ _ _ _ _
  · rw [adj_flip,(T.net_simple _).symm]
    exact M.on_join _ _ _ _ _
  · exact M.on_cell _ _ _ _ _ _

end Comparison

end Cells
end ConnectedDS
