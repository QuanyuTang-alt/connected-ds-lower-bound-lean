module

public import ConnectedDS.LeafStep
public import ConnectedDS.EncodedGraph
public import ConnectedDS.TwoSigns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
open BinaryWeights
variable {I : Type} [Fintype I] [DecidableEq I] {X : Matrix I I ℤ} {a b n : ℕ}

theorem make_graph (h : Adjacency X) (h0 : defect X = 0) (hm : Limits X a)
    (hn : Fintype.card I + a + 10 ≤ n) (hb : (n^2)^(a+1) < 2^b) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (Y : Matrix J J ℤ),
      Fintype.card J = Fintype.card I + extra a b ∧ Adjacency Y ∧ Induces X Y ∧ Units Y := by
  have ho (s : ℤ) (hs : s*s = 1) : Odd (modulus (signed s X)) := by
    rw [odd_test,signed_mod_two hs]
    exact h0
  have hh (s : ℤ) (hs : s*s = 1) : MaxNull (signed s X) (a+1) :=
    fun p _ => (hm s hs p).trans (Nat.le_succ a)
  have hp : (1 : ℤ)*1 = 1 := rfl
  have hn' : (-1 : ℤ)*(-1) = 1 := by norm_num
  obtain ⟨J,fj,dj,C,D,hj,hC,hD,ht,hs⟩ := two_signs hn le_rfl (sign_bound h hp)
    (sign_bound h hn') (sign_symm h _) (sign_symm h _) (ho _ hp) (ho _ hn') (hh _ hp) (hh _ hn')
  let _ := fj
  let _ := dj
  have hB : (((n^2)^(a+1)*1 : ℕ) : ℤ) < 2^b := by simpa using (Int.ofNat_lt.mpr hb)
  obtain ⟨L,fl,dl,hl,⟨Y⟩⟩ := encoder (b := b) (fromCols C D) (by
    rintro i (j|j)
    · exact lt_of_le_of_lt (hC i j) hB
    · exact lt_of_le_of_lt (hD i j) hB)
  let _ := fl
  let _ := dl
  exact ⟨Vertex (I ⊕ J) L J,inferInstance,inferInstance,encoded X Y,encoded_size hj hl,
    encoded_graph h Y,encoded_induces X Y,encoded_units ht hs Y⟩

@[expose] def overhead (a b : ℕ) := a + extra (a+a) b

/-- A graph with bounded modular nullities at the two shifts has
an induced extension with both determinants units. -/
theorem graph_extension (h : Adjacency X) (hm : Limits X a)
    (hn : Fintype.card I + 3*a + 10 ≤ n) (hb : (n^2)^(a+a+1) < 2^b) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (Y : Matrix J J ℤ),
      Fintype.card J = Fintype.card I + overhead a b ∧ Adjacency Y ∧ Induces X Y ∧ Units Y := by
  have hl : defect X ≤ a := hm 1 (by simp) 2
  obtain ⟨J,fj,dj,Y,hj,hy,he,hd,hY⟩ := leaves_exist h hl hm
  let _ := fj
  let _ := dj
  obtain ⟨K,fk,dk,Z,hk,hz,hf,hu⟩ := make_graph hy hd hY (by omega) hb
  rw [hj,Nat.add_assoc] at hk
  exact ⟨K,fk,dk,Z,hk,hz,he.trans hf,hu⟩

end Border
end ConnectedDS
