module

public import ConnectedDS.SoloEdges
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

omit [Fintype R] in
theorem zone_static (t : Kind R) (e : Zone) : Static (B := B) (zone e t) := by
  constructor
  · intro j r
    simp [zone,role,kind,dotProduct,← sum_mul,spin_sum]
  · intro j k h z; simp [zone,h,role]

theorem contact_needed {w : W} (hw : M.Outside w) {r : R} {t : Fin B} {p : Label}
    (he : Q.adj w (M.pos t r p) ≠ 0) : M.outsideMark r w ≠ 0 := by
  have hh := M.positive_edge (t := .inr r) (w := M.pos t r p)
    ((adj_binary _ _ _).resolve_left he) (M.loc_pos t r p).has
  rw [role_flat,M.outside_flat hw _ (by simp [dotProduct,spin_sum]),Pi.one_apply,one_mul] at hh
  exact hh

theorem on_contact {w : W} (hw : M.Outside w) {r : R} {j : Fin B} {k : K}
    (hr : T.contact r = some (j,k)) (t : Fin B) (p : Label) :
    Q.adj w (M.pos t r p) = delta j t * (Q.cols.col (.inl k) w * delta lead p) := by
  let c := Q.cols.col (Sum.inl k) w
  have hc : Binary c := col_binary _ _ _
  have h (f : Label → ℝ) (hf : spin ⬝ᵥ f = 0) :
      (∑ l, (fun q => Q.adj w (M.pos l r q)) ⬝ᵥ f) = (c • delta lead) ⬝ᵥ f := by
    rw [← M.on_flat _ _ hf,M.outside_flat hw r hf,M.outside_eq,hr,smul_dotProduct,delta_dot]
    exact mul_comm _ c

  refine match_single (i := j) h (fun _ _ => adj_binary _ _ _)
    (fun q => hc.mul (delta_binary _ _))
    (by rw [smul_dotProduct,delta_dot,spin_lead,smul_eq_mul,mul_one]
        rcases hc with e|e <;> norm_num [e]) ?_ t p
  intro l q he
  have hn := M.contact_needed hw he
  rw [M.outside_eq,hr] at hn
  have h1 : M.val.Reads (left (Site B R) (P.cols.col k)) := by
    rw [← glue_col_l P (T.core a) (T.aux a d)]
    exact M.toTransport.reads _
  have h2 := M.part (region l) (.inr r)
  have hv : M.probe (zone (region l) (.inr r)) (M.pos l r q) = 1 := by
    rw [pos,M.visit (zone_static _ _)]
    simp [zone,role,kind,delta]
  have hx : M.val.apply (left (Site B R) (P.cols.col k)) w = 1 := by
    rw [M.exterior];exact hc.resolve_left hn
  obtain ⟨x|x,y|⟨m,z|⟨s,n⟩⟩,hi,hy,hh⟩ := h2.2.edge h1 h2.1 (adj_binary Q)
    ((adj_binary _ _ _).resolve_left he) hx hv <;> simp [zone,role,kind,delta] at hi hy
  have hg : region l = region m := by by_contra h; simp [h] at hy
  have hrs : r = s := by simpa [hg] using hy
  subst s
  rw [Board.model,glue_adj_lr] at hh
  obtain ⟨k',_,hk⟩ := of_not_not (mt (fun hn => ind_false hn) hh)
  change T.contact r = some (m,k') ∧ n = lead at hk
  have hj := (Prod.mk.inj (Option.some.inj (hr.symm.trans hk.1))).1
  obtain ⟨e,he⟩ := T.ends hr
  exact end_inj ((region_eq T.many hg e).mpr (hj ▸ he)) he

theorem no_contact {w : W} (hw : M.Outside w) {r : R} (hr : T.contact r = none)
    (t : Fin B) (p : Label) : Q.adj w (M.pos t r p) = 0 := by
  by_contra h
  have hn := M.contact_needed hw h
  rw [M.outside_eq,hr] at hn
  exact hn rfl

end Comparison

end Cells
end ConnectedDS
