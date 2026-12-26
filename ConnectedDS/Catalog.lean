module

public import ConnectedDS.Multiplex
public import ConnectedDS.Gain
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open PathPoly Multiplex
variable {S : Scheme} {I : Type} [Fintype I]

abbrev Catalog (S : Scheme) (I : Type) := I → Word S.g S.d S.B

@[expose] def factorList (S : Scheme) (w : S.Catalog I) (i : I × Bool) :=
  overR (pathFactor (Word.rows (w i.1)) i.2)

@[expose] def signature (S : Scheme) (k : ℕ) (w : S.Catalog I) :=
  code k (S.factorList w)

omit [Fintype I] in
theorem factor_simple (h : 1024 ≤ S.g) (hn : 2 ≤ S.n) (w : S.Catalog I) (i) :
    SimpleFactor (S.factorList w i) := path_simple h _ _ hn

omit [Fintype I] in
theorem factor_degree (w v : S.Catalog I) (i) :
    (S.factorList w i).natDegree = (S.factorList v i).natDegree := by
  rcases i with ⟨i,c⟩
  cases c <;> simp [factorList,overR_degree,pathFactor]

omit [Fintype I] in
theorem factor_injective (hg : 1024 ≤ S.g) : Function.Injective (S.factorList (I := I)) := by
  obtain ⟨p,hp,hg',_⟩ := Nat.exists_prime_lt_and_le_two_mul S.g S.g_pos.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  intro u v he
  funext i
  have h₀ : K (Word.rows (u i)) = K (Word.rows (v i)) :=
    overR_injective (congrFun he (i,false))
  have h₁ : K (Word.rows (u i)).tail = K (Word.rows (v i)).tail :=
    overR_injective (congrFun he (i,true))
  apply Word.decode_rows (by omega : 16 < p) hg'.le
  simp only [h₀,h₁]

theorem signature_monic (hg : 1024 ≤ S.g) (hn : 2 ≤ S.n) (k : ℕ) (u : S.Catalog I) :
    (S.signature k u).Monic :=
  monic (factor_simple hg hn u)

theorem catalog_unique (hg : 1024 ≤ S.g) (hn : 2 ≤ S.n) {k : ℕ} {u v : S.Catalog I}
    (hm : ∀ t, (S.signature k v).rootMultiplicity t ≤
      (S.signature k u).rootMultiplicity t + 3*k) :
    u = v :=
  factor_injective hg (decode (factor_simple hg hn u) (factor_simple hg hn v)
    (factor_degree u v) hm)

end Scheme
end ConnectedDS
