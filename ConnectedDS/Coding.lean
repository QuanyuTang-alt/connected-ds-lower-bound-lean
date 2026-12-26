module

public import ConnectedDS.ListCount
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

public section
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {g d B j : ℕ}

/-- The position labels used by the chain, in block order. -/
@[expose] def Word.symbol (u : Word g d B) (i : Fin (B * (d*g))) : Fin g :=
  let x := finProdFinEquiv.symm i
  let y := finProdFinEquiv.symm x.2
  u x.1 y.1 y.2

theorem Word.symbol_injective : Function.Injective (Word.symbol (g := g) (d := d) (B := B)) := by
  intro u v h
  funext b l
  apply Equiv.ext
  intro i
  have h' := congrFun h (finProdFinEquiv (b,finProdFinEquiv (l,i)))
  simpa [Word.symbol] using h'

@[expose] def Word.symbols (u : Word g d B) := List.ofFn (Word.symbol u)

@[simp] theorem Word.length_symbols (u : Word g d B) : (Word.symbols u).length = B * (d*g) :=
  List.length_ofFn

theorem Word.symbols_injective : Function.Injective (Word.symbols (g := g) (d := d) (B := B)) :=
  List.ofFn_injective.comp Word.symbol_injective

theorem length_encoded {α β : Type} {f : α → List β} (h : ∀ a, (f a).length = j)
    (s : List α) : (s.flatMap f).length = s.length * j := by
  induction s with
  | nil => simp
  | cons a s ih => simp [h, ih, Nat.add_mul, Nat.add_comm]

theorem fixed_length_injective {α β : Type} {f : α → List β}
    (h : ∀ a, (f a).length = j) (hi : Function.Injective f) {s t : List α}
    (hl : s.length = t.length) (he : s.flatMap f = t.flatMap f) : s = t := by
  induction s generalizing t with
  | nil => simpa using hl.symm
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      rw [List.flatMap_cons, List.flatMap_cons] at he
      obtain ⟨hab,hst⟩ := List.append_inj he ((h a).trans (h b).symm)
      rw [hi hab, ih (by simpa using hl) hst]

/-- A fixed-length binary code for the alphabet. -/
@[expose] def bitsEquiv (j : ℕ) : Fin (2^j) ≃ (Fin j → Bool) :=
  Fintype.equivOfCardEq (by simp)

@[expose] def bits (v : Fin (2^j)) := List.ofFn (bitsEquiv j v)

@[simp] theorem length_bits (v : Fin (2^j)) : (bits v).length = j := List.length_ofFn

theorem bits_injective : Function.Injective (bits (j := j)) :=
  List.ofFn_injective.comp (bitsEquiv j).injective

end ConnectedDS
