module

public import ConnectedDS.TwoPaths
public import ConnectedDS.ChainRealization
public import ConnectedDS.ContactEval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A single component is excited on its row side with coefficient 1/4. -/
@[expose] def gain (A : Matrix I J ℝ) (x : I → ℝ) (t : ℝ) :=
  responseAt (shift (signedLevels A) t) (levelZero (Sum.elim x 0)) / 16

theorem Realized.gain_eq {A : Matrix I J ℝ} {x : I → ℝ} {p : ℤ[X]} {f : ℝ → ℝ}
    (h : Realized A x p f) :
    ∀ᶠ t in atTop, gain A x t = ev t U * ev t tau * f t / 16 := by
  unfold Realized at h
  filter_upwards [h] with t ht
  rw [gain, ht.2]

namespace Scheme
open QuaternionWord
variable {S : Scheme}

@[expose] def pathGain (S : Scheme) (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (c : Bool) :=
  gain (S.pathRect h u c) (start S.steps c)

@[expose] def chainGain (S : Scheme) (h : 1024 ≤ S.g) (u : S.Lists) (ν : Index) :=
  gain (S.chainRect h u) (S.ends u ν)

theorem contact_gain (h : 1024 ≤ S.g) (hn : 2 ≤ S.n) (hr : 0 < S.r)
    (u : Word S.g S.d S.B) (v : S.Lists) (ν : Index) :
    ∀ᶠ t in atTop, S.pathGain h u false t + S.pathGain h u true t +
      S.chainGain h v ν t = value (Word.rows u) S.j S.r (product v ν 0) t := by
  filter_upwards [(pathProfile h u false hn).gain_eq,(pathProfile h u true hn).gain_eq,
    (chainProfile h v ν hr).gain_eq,value_eq (Word.rows u) S.j S.r (product v ν 0) hr]
    with t hf hc hq hv
  rw [pathGain,pathGain,chainGain,hf,hc,hq,hv]
  simp only [pathValue,Bool.false_eq_true,↓reduceIte,endValue,sumEntries]
  ring

theorem retained_gain (h : 1024 ≤ S.g) (hn : 2 ≤ S.n) (hr : 0 < S.r)
    (V : S.Values) (u : S.Lists) (z : ↥V.values) :
    ∀ᶠ t in atTop, S.pathGain h u false t + S.pathGain h u true t +
      S.chainGain h (V.word z) V.coord t =
      ev t ((S.pole u).num z.val) / ev t (S.pole u).den := by
  have hh := contact_gain h hn hr u (V.word z) V.coord
  rw [V.realizes] at hh
  exact hh

end Scheme
end ConnectedDS
