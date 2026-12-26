module

public import ConnectedDS.Road
public import ConnectedDS.CellNet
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

abbrev Zone := Option Bool

@[expose] def region (j : Fin B) : Zone :=
  if endAt false j then some false else if endAt true j then some true else none

theorem region_end (hb : 2 ≤ B) (j : Fin B) (e : Bool) :
    region j = some e ↔ endAt e j := by
  cases e <;> unfold region <;> split_ifs <;> simp_all [endAt]; omega

theorem region_eq (hb : 2 ≤ B) {j k : Fin B} (h : region j = region k) :
    ∀ e, endAt e j ↔ endAt e k := by
  intro e; rw [← region_end hb,← region_end hb,h]

theorem end_inj {e : Bool} {j k : Fin B} (h : endAt e j) (g : endAt e k) : j = k := by
  cases e <;> simp [endAt] at h g <;> omega

@[expose] def box (z : Solo) (c : Fin B → ℝ) : Site B R → ℝ
  | (j,.inl t) => delta z t * c j
  | (_,.inr _) => 0

@[expose] def sheet (r : R) (f : Fin B → Label → ℝ) : Site B R → ℝ
  | (_,.inl _) => 0
  | (j,.inr (s,p)) => delta r s * f j p

@[expose] def slab (r : R) (c : Fin B → ℝ) (f : Label → ℝ) : Site B R → ℝ :=
  sheet r (fun j p => c j * f p)

@[expose] def role (t : Kind R) (x : Site B R) := delta t (kind x.2)
@[expose] def zone (e : Zone) (t : Kind R) (x : Site B R) := role t x * delta e (region x.1)

@[expose] def flat (r : R) (f : Label → ℝ) : Site B R → ℝ := slab r 1 f

theorem role_box (z : Solo) : role (B := B) (R := R) (.inl z) = box z 1 := by
  funext x;rcases x with ⟨j,t|⟨r,p⟩⟩ <;> simp [role,kind,delta,box]

theorem role_flat (r : R) : role (B := B) (.inr r) = flat r 1 := by
  funext x;rcases x with ⟨j,t|⟨s,p⟩⟩ <;> simp [role,kind,delta,flat,slab,sheet]

theorem zone_box (z : Solo) (e : Zone) :
    zone (B := B) (R := R) e (.inl z) = box z (fun j => delta e (region j)) := by
  funext x;rcases x with ⟨j,t|⟨r,p⟩⟩ <;> simp [zone,role_box,box]

@[expose] def slice (e : Zone) (r : R) (f : Label → ℝ) : Site B R → ℝ :=
  slab r (fun j => delta e (region j)) f

theorem zone_slice (r : R) (e : Zone) : zone (B := B) e (.inr r) = slice e r 1 := by
  funext x;rcases x with ⟨j,t|⟨s,p⟩⟩ <;> simp [zone,role,kind,delta,slice,slab,sheet]

theorem flat_decomp (r : R) (f : Label → ℝ) :
    flat (B := B) r f = ∑ e, slice e r f := by
  funext x;rcases x with ⟨j,t|⟨s,p⟩⟩ <;> simp [flat,slab,slice,sheet,delta]

theorem role_decomp (t : Kind R) : role (B := B) t = ∑ e, zone e t := by
  funext x; simp [zone,delta]

theorem slice_mix (e : Zone) (r : R) (f : Label → ℝ) :
    slice (B := B) e r f = mix (fun p => slice e r (delta p)) f := by
  funext x
  rw [mix_apply]
  rcases x with ⟨j,t|⟨s,p⟩⟩ <;> simp [slice,slab,sheet,dotProduct,delta]

end Cells
end ConnectedDS
