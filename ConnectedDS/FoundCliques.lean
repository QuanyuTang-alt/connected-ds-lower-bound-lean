module

public import ConnectedDS.Remaining
public import ConnectedDS.Assigned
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

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

variable {F : Matrix V J ℝ} {Z ε δ t T : ℝ}

structure Located (M : Matrix V V ℝ) (U : Type) [Fintype U] [DecidableEq U]
    (α : H → ℝ) (n T P : ℝ) where
  s : H → ℕ
  pos : ∀ i, 0 < s i
  lower : ∀ i, P/2 ≤ s i
  upper : ∀ i, (s i:ℝ) ≤ 2*P
  close : ∀ i, |α i - s i| ≤ 10*((Fintype.card H:ℝ)+1)
  f : H → U
  B : Matrix U U ℝ
  residual : Residual B n T
  e : Space U s ≃ V
  form : M.submatrix e e = join s B f

theorem Clusters.locate (C : Clusters M F Z U H) {E : Frame M I} (a : Binary M)
    (h : Support M F Z) (d : DenseTop E o n) (g : Bounded E o P ε)
    (b : Bands E.val o w p P ρ) (hs : Short E.val o w P t)
    (ht : Limits n P ε δ ρ Z (Fintype.card H)) (r : Room n P t T (Fintype.card H))
    (hp : ∀ i, P ≤ p i)
    (hsep : ∀ i j, i ≠ j → 100*((Fintype.card H:ℝ)+1) ≤ |(p i:ℝ) - p j|)
    (hc : Fintype.card V = Fintype.card U + ∑ i, p i) :
    Nonempty (Located M U (E.val ∘ w) n T P) := by
  have hcard : ∑ i, (C.p i:ℝ) = ∑ i, (p i:ℝ) := by
    have hh := Fintype.card_congr C.e
    rw [space_card,hc] at hh
    exact_mod_cast Nat.add_left_cancel hh
  have hl : (Fintype.card H:ℝ)*P ≤ ∑ i, (C.p i:ℝ) := by
    rw [hcard]
    simpa using sum_le_sum (s := univ) (fun i _ => hp i)
  have cn := C.narrow a h g d ht hl
  obtain ⟨R⟩ := switch_eq C.e C.form
  have ha := plug_binary (s := C.p) C.binary cn.bits
  have hd := R.dense a ha d (Fintype.card_congr C.e)
  have hb : Bands (R.move E).val o w p P ρ := b
  obtain ⟨hone,hy⟩ := hb.single cn ha hd r.far hcard
  obtain ⟨f,hf⟩ := choose_port cn hone
  obtain ⟨hr⟩ := remaining C.binary cn hd hs r hone hy
  obtain ⟨e,he⟩ := match_order (d := E.val ∘ w) hsep
    (fun i => (b.slots i).trans (by linarith [ht.thin])) (hb.coarse cn ha hd r.far hcard)
  refine ⟨⟨C.p ∘ e,fun i => C.pos _,fun _ => cn.half _,fun _ => cn.two _,he,
    f ∘ e,C.B,hr,(align U C.p e).trans C.e,?_⟩⟩
  have he' : C.A = direct f := by ext; exact hf _ _
  have hh := congrArg (fun A => Matrix.submatrix A (align U C.p e) (align U C.p e)) C.form
  exact hh.trans (align_eq _ _ he')

theorem locate {E : Frame M I} (a : Binary M)
    (h : Support M F Z) (d : DenseTop E o n) (g : Bounded E o P ε)
    (b : Bands E.val o w p P ρ) (hs : Short E.val o w P t)
    (ht : Limits n P ε δ ρ Z (Fintype.card H)) (r : Room n P t T (Fintype.card H))
    (hp : ∀ i, P ≤ p i)
    (hsep : ∀ i j, i ≠ j → 100*((Fintype.card H:ℝ)+1) ≤ |(p i:ℝ) - p j|)
    (hc : Fintype.card V = Fintype.card U + ∑ i, p i)
    (hr : Fintype.card J = Fintype.card U + Fintype.card H) :
    Nonempty (Located M U (E.val ∘ w) n T P) := by
  have hn : (Fintype.card U:ℝ) + Fintype.card H*P ≤ Fintype.card V := by
    rw [hc,Nat.cast_add,Nat.cast_sum]
    exact add_le_add le_rfl (by simpa using sum_le_sum (s := univ) (fun i _ => hp i))
  obtain ⟨C⟩ := force_clusters a h ht.toTolerance (g.spread h d a ht.high ht.cover ht.tiny) hr hn
  exact C.locate a h d g b hs ht r hp hsep hc

end Reader
end ConnectedDS
