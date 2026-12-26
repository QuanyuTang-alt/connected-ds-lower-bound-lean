module

public import ConnectedDS.LowerPowers
public import ConnectedDS.RecoverPorts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
  {p : L × K → ℕ} {n τ d : ℝ} {P : Marked V K}

@[expose] def whole (P : Marked V K) (p : L × K → ℕ) :=
  Reader.join p (base P) (Sum.inr ∘ Prod.snd)

theorem base_binary (P : Marked V K) : Reader.Binary (base P) := raise_binary (base_adj P)

theorem whole_binary (P : Marked V K) (p : L × K → ℕ) : Reader.Binary (whole P p) :=
  plug_binary (base_binary P) (direct_bit _)

theorem port_one (P : Marked V K) (i j : K) : base P (.inr i) (.inr j) = 1 := by
  by_cases h : i=j <;> simp [base,raise_apply,baseMat,core,grow,clique,h]

theorem port_deg (P : Marked V K) (i : K) :
    deg (base P) (.inr i) = 2 + (Fintype.card K:ℝ) := by
  rw [deg,Fintype.sum_sum_type]
  have he (t : Wing V K) : base P (.inr i) (.inl t) = (start V K t i:ℝ) := by
    simp [base,baseMat,raise_apply,core,grow]
  simp_rw [he,start_col,port_one]
  simp [point,Pi.single_apply,sum_add_distrib]
  ring

theorem move_core (p : L × K → ℕ) {M : Matrix (Core V K) (Core V K) ℝ}
    {w : K → Core V K} (e : Core V K ≃ Core V K)
    (he : M.submatrix e e = base P) (hw : ∀ i, e (.inr i) = w i) :
    let g := Equiv.sumCongr e (Equiv.refl (Cloud p))
    (Reader.join p M (w ∘ Prod.snd)).submatrix g g = whole P p := by
  ext (i|v) (j|u)
  · exact congrArg (fun N : Matrix (Core V K) (Core V K) ℝ => N i j) he
  · change (if e i = w u.1.2 then (1:ℝ) else 0) = if i = .inr u.1.2 then 1 else 0
    simp [← hw]
  · change (if e j = w v.1.2 then (1:ℝ) else 0) = if j = .inr v.1.2 then 1 else 0
    simp [← hw]
  rfl

theorem support_dec {J : Type} [Fintype J] {d d' : DecidableEq J}
    {M : Matrix U U ℝ} {F : Matrix U J ℝ} {z : ℝ}
    (h : @Support U J _ _ d M F z) : @Support U J _ _ d' M F z := by
  cases Subsingleton.elim d d'
  exact h

@[expose] def switch_dec {J : Type} [Fintype J] {dv dv' : DecidableEq V}
    {dj dj' : DecidableEq J} {M : Matrix V V ℝ} {N : Matrix J J ℝ}
    (h : @Switch V _ dv J _ dj M N) : @Switch V _ dv' J _ dj' M N := by
  cases Subsingleton.elim dv dv'
  cases Subsingleton.elim dj dj'
  exact h

theorem read (q : Ready p n τ d) (hb : Base (base P) n τ)
    (hd : 2 + (Fintype.card K:ℝ) ≤ d)
    (hc : (Fintype.card (Space (Core V K) p):ℝ) = n)
    {F : Matrix (Space (Core V K) p) (Core V K ⊕ L × K) ℝ}
    (hf : Support (whole P p) F (volume p))
    {M : Matrix U U ℝ} (S : Switch (whole P p) M) (hm : Reader.Binary M)
    (hz : Fintype.card U = Fintype.card (Space (Core V K) p)) :
    ∃ Q : Marked V K, Input.EqualMoments P Q 2 ∧
      ∃ e : Space (Core V K) p ≃ U, M.submatrix e e = whole Q p := by
  obtain ⟨B,w,hB,hw,hh,f,hf'⟩ := recover_ports q hb Sum.inr_injective (port_one P)
    (fun i => (port_deg P i).le.trans hd) hc (support_dec hf) (switch_dec S) hm hz
  obtain ⟨Q,hq,e,he,hwe⟩ := restore_base P hB hw hh
  let g := Equiv.sumCongr e (Equiv.refl (Cloud p))
  refine ⟨Q,hq,g.trans f,?_⟩
  change (M.submatrix f f).submatrix g g = _
  rw [hf']
  exact move_core p e he hwe

end Arms

end Reader
end ConnectedDS
