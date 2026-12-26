module

public import ConnectedDS.Model
public import ConnectedDS.NormTail
public import ConnectedDS.GraphCard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

abbrev Bundle (I : Type) (r : ℕ) := (Fin r → I → Bool) × SimpleGraph (Fin r)
abbrev Spare (r : ℕ) := SimpleGraph (Fin r) × (Fin r → Bool)

@[expose] def bundle (σ : Toss I r) : Bundle I r × Spare r :=
  let z := Concentration.partition (Equiv.refl (Fin r)) (fun p => σ p.2 (.inr p.1))
  ((cables σ,z.1),z.2)

omit [Fintype I] [DecidableEq I] in
theorem bundle_inj : Function.Injective (bundle (I := I) (r := r)) := by
  intro σ τ h
  have h1 : cables σ = cables τ := congrArg (fun z => z.1.1) h
  have h2 := congrArg (fun z => (z.1.2,z.2)) h
  have h3 : (fun p : Fin r × Fin r => σ p.2 (.inr p.1)) =
      (fun p => τ p.2 (.inr p.1)) :=
    Concentration.partition_inj (Equiv.refl _) h2
  funext j i
  cases i with
  | inl i => exact congrFun (congrFun h1 j) i
  | inr k => exact congrFun h3 (k,j)

theorem bundle_card : Fintype.card (Bundle I r) = 2^(Fintype.card I*r + r.choose 2) := by
  simp only [Bundle,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    graph_card,pow_add,pow_mul]

@[expose] def unpack (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) :
    Toss I r ≃ (Bundle I r × Spare r) := by
  apply Equiv.ofBijective bundle
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨bundle_inj,?_⟩
  rw [Fintype.card_prod,bundle_card]
  simp only [Toss,Site,Spare,Fintype.card_fun,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_prod,graph_card,← pow_mul,← pow_add]
  congr 1
  have hh := Nat.two_mul_choose_two r
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.succ_sub_one] at hh
    nlinarith

@[expose] def assemble (G : SimpleGraph I) (B : Bundle I r) : SimpleGraph (Site I r) where
  Adj i j := match i,j with
    | .inl i,.inl j => G.Adj i j
    | .inr i,.inr j => B.2.Adj i j
    | .inr i,.inl j => B.1 i j = true
    | .inl i,.inr j => B.1 j i = true
  symm := by
    constructor
    rintro (i|i) (j|j)
    · exact G.adj_comm i j |>.mp
    · exact id
    · exact id
    · exact B.2.adj_comm i j |>.mp
  loopless := by
    constructor
    rintro (i|i)
    · exact G.loopless.irrefl i
    · exact B.2.loopless.irrefl i

omit [Fintype I] [DecidableEq I] in
theorem assemble_left (G : SimpleGraph I) (B : Bundle I r) :
    (assemble G B).comap Sum.inl = G := by ext i j; rfl

omit [Fintype I] [DecidableEq I] in
theorem active_bundle (G : SimpleGraph I) (σ : Toss I r) :
    active G σ = assemble G (bundle σ).1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · simp [active,edge,addr,assemble,bundle,cables]
  · simp [active,edge,addr,assemble,bundle,cables]
  · rcases lt_trichotomy i j with h|h|h
    · simp [active,edge,addr,assemble,bundle,Concentration.partition,Concentration.sample,
        h,h.ne',h.not_gt]
    · subst j; simp
    · simp [active,edge,addr,assemble,bundle,Concentration.partition,Concentration.sample,
        h,h.ne,h.not_gt]

omit [Fintype I] [DecidableEq I] in
theorem assemble_inj : Function.Injective
    (fun z : SimpleGraph I × Bundle I r => assemble z.1 z.2) := by
  rintro ⟨G,x,H⟩ ⟨G',x',H'⟩ h
  have hh (i j) := iff_of_eq (congrArg (fun G : SimpleGraph (Site I r) => G.Adj i j) h)
  exact Prod.ext (SimpleGraph.ext (funext fun i => funext fun j => propext (hh (.inl i) (.inl j))))
    (Prod.ext (funext fun i => funext fun j => Bool.eq_iff_iff.mpr (hh (.inr i) (.inl j)))
      (SimpleGraph.ext (funext fun i => funext fun j => propext (hh (.inr i) (.inr j)))))

@[expose] def compose (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) :
    (SimpleGraph I × Bundle I r) ≃ SimpleGraph (Site I r) := by
  apply Equiv.ofBijective (fun z => assemble z.1 z.2)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨assemble_inj,?_⟩
  rw [Fintype.card_prod,bundle_card,graph_card,graph_card,Fintype.card_sum,
    Fintype.card_fin,choose_two_add,← pow_add]
  congr 1;omega

theorem bundle_prob (G : SimpleGraph I) (P : SimpleGraph (Site I r) → Prop) :
    prob (fun σ => P (active G σ)) = prob (fun B => P (assemble G B)) := by
  simp_rw [active_bundle]
  have h := prob_equiv (unpack I r) (fun z => P (assemble G z.1))
  rw [prob_prod (fun z : Bundle I r × Spare r => P (assemble G z.1))] at h
  simp only [prob,mean_const] at h
  exact h

end Input
end ConnectedDS
