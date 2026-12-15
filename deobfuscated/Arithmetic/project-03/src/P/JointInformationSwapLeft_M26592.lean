module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.EntropyReindex_M16439

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteDistribution_2
open Finset Real

variable {Ω α α' β γ : Type}

theorem joint_information_congr_right (hL : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h_loc_1991 : μ.observable_dependence Y Z) (h_le_5853 : μ.observable_dependence Z Y) : μ.joint_information X Y = μ.joint_information X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 h_loc_1991) ((hL μ X Y Z hμ).2.2.2.1 h_le_5853)

theorem joint_information_swap_left (μ : AdicLiftingConditions Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.joint_information (fun ω => (X ω, X' ω)) Y = μ.joint_information (fun ω => (X' ω, X ω)) Y := by
  unfold AdicLiftingConditions.joint_information
  congr 1
  exact (AdicRealBound.entropy_reindex μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem joint_information_eq_of_independence (hL : number_field_arithmetic_condition_2) {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.observable_dependence (fun ω => (Y ω, X ω)) X') (h₂ : μ.observable_dependence (fun ω => (Y ω, X' ω)) X) :
    μ.joint_information X Y = μ.joint_information X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.joint_information X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.joint_information X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := joint_information_swap_left μ X X' Y
  linarith

end Corollaries_1.SumProduct_1.FiniteDistribution_2
