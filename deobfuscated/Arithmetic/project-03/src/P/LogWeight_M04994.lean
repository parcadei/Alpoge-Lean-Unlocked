module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.LogarithmicSums
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def log_weight (p : ℝ) : ℝ := p - p * Real.log p

def truncated_pair_statistic (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.analytic_component_size (fun ω => R < |(X ω : ℝ)|) + μ₂.analytic_component_size (fun ω => R < |(Y ω : ℝ)|)

def weighted_log_sum_1 (μ : AdicLiftingConditions Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) *
    log_weight (μ.analytic_component_size (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.analytic_component_size (fun ω => lam ω = l))

def joint_lifting_condition (ε : ℝ) (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.adic_lifting_property ∧ μ₂.adic_lifting_property ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.analytic_component_size (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.analytic_component_size fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.analytic_component_size (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.analytic_component_size fun ω => mu ω = l) ∧
  (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.joint_information (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.joint_information (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.joint_information (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.joint_information (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end Corollaries_1.SumProduct_1.LogarithmicSums
