module

public import ConnectedDS.Calibration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

open Polynomial
variable {A B : Probe U K n T} {i j : K} {m r : ℕ} {t : ℝ}

variable {u s ξ a : ℝ} {θ : K → Option K → K → ℝ}

@[expose] def volume {H : Type} [Fintype H] (p : H → ℕ) := ∏ i, (p i : ℝ)

structure Ready (p : L × K → ℕ) (n τ d : ℝ) : Prop where
  witness : ∃ T P R g ρ η ε δ a b κ u s ξ θ,
    Setup p Prod.snd n τ T P R g ρ η ε δ (volume p) a b ∧
    Calibration n T P g η κ d (Fintype.card K) u s ξ ∧
    ∀ α, Samples p α n T P ρ →
      (∃ b D, Separate p α b D n P) ∧
      (∃ o W, Ordered p α o g W n P) ∧ Grid p α P g κ u s θ

theorem Ready.large (q : Ready p n τ d) (l : L × K) : 2 < p l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := q.witness
  exact_mod_cast h.limits.large.trans_le (h.layout.low l)

theorem Setup.relabel {ε δ Z c : ℝ}
    (q : Setup p Prod.snd n τ T P R g ρ η ε δ Z c b)
    (hv : Function.Injective v) :
    Setup p (v ∘ Prod.snd) n τ T P R g ρ η ε δ Z c b := by
  refine ⟨q.layout,q.room,q.precision,⟨q.paired.pos,q.paired.remote,?_⟩,
    q.ceiling,q.margin,q.limits,q.short,q.width⟩
  intro l
  obtain ⟨i,hi,he,hh,hj⟩ := q.paired.twin l
  exact ⟨i,hi,congrArg v he,hh,fun j hj₁ hj₂ hj₃ => hj j hj₁ hj₂ (hv hj₃)⟩

theorem recover_ports (q : Ready p n τ d) {Y : Matrix U U ℝ}
    (hb : Base Y n τ) (hv : Function.Injective v)
    (he : ∀ i j, Y (v i) (v j) = 1) (hd : ∀ i, deg Y (v i) ≤ d)
    (hc : (Fintype.card (Space U p):ℝ) = n)
    {F : Matrix (Space U p) (U ⊕ (L × K)) ℝ}
    (hf : Support (join p Y (v ∘ Prod.snd)) F (volume p))
    (S : Switch (join p Y (v ∘ Prod.snd)) M) (hm : Binary M)
    (hz : Fintype.card V = Fintype.card (Space U p)) :
    ∃ (Y' : Matrix U U ℝ) (w : K → U), Binary Y' ∧ Function.Injective w ∧
      (∀ k, k ≤ 10 → ∀ i j, (Y^k) (v i) (v j) = (Y'^k) (w i) (w j)) ∧
      ∃ e : Space U p ≃ V, M.submatrix e e = join p Y' (w ∘ Prod.snd) := by
  obtain ⟨T,P,R,g,ρ,η,ε,δ,a,b,κ,u,s,ξ,θ,h,cal,all⟩ := q.witness
  obtain ⟨α,hs,h1,Y',⟨r'⟩,f,h2,h3,iso⟩ := force (h.relabel hv) hb hc hf
    (Fintype.card_sum) S hm hz
  obtain ⟨⟨_,_,h4⟩,⟨_,_,h5⟩,hw⟩ := all α hs
  obtain ⟨w,hi,rfl⟩ := ordered_ports h4 h5 hv h3
  obtain ⟨r⟩ := (h.relabel hv).residual hb
  let A : Probe U K n T := ⟨Y,r,v,hv⟩
  let B : Probe U K n T := ⟨Y',r',w,hi⟩
  have hl : Light A d := ⟨hd,he⟩
  have c : Readout A B p α P R g ρ η := ⟨h1,h2,hs,h.precision⟩
  exact ⟨Y',w,r'.binary,hi,fun k hk i j => c.equal_moments hw cal hl i j k hk,iso⟩

end Reader
end ConnectedDS
