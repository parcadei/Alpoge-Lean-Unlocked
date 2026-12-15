module
public import P.Prods_M81064
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure AdicLiftingConditions (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace AdicLiftingConditions
variable {Ω Ω' α β γ : Type}

def adic_lifting_property (μ : AdicLiftingConditions Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def analytic_component_size (μ : AdicLiftingConditions Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def adic_integral (μ : AdicLiftingConditions Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def exists_uniform_residue_bound (μ : AdicLiftingConditions Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.analytic_component_size fun ω => X ω = x)

def joint_information (μ : AdicLiftingConditions Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.exists_uniform_residue_bound (fun ω => (X ω, Y ω)) - μ.exists_uniform_residue_bound Y

def exists_uniform_eventual_bound (s : Finset Ω) : AdicLiftingConditions Ω := ⟨s, fun _ => 1 / #s⟩

def witt_filtration_finset_prod (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') : AdicLiftingConditions (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def nonempty_limit_model_reindex (μ : AdicLiftingConditions Ω) (W : Ω → γ) : AdicLiftingConditions (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.analytic_component_size fun ω => W ω = W p.1⟩

def observable_dependence (μ : AdicLiftingConditions Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end AdicLiftingConditions

section Field
variable {K : Type} [Field K] [NumberField K]

def valuation_pow_degree_le_of_total_degree_le (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def log_residue_norm (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def affineHeight_1 (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def exists_surjective_residue_map_1 (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ valuation_pow_degree_le_of_total_degree_le q (y - x)} else ∅

variable (K) in
def embedding_norm_bound_of_galois_bounds : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure RationalShadowApproximation (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace RationalShadowApproximation
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : RationalShadowApproximation K)

def exists_computable_theta_level : AdicLiftingConditions (K × K × K) := AdicLiftingConditions.exists_uniform_eventual_bound (σ.A' ×ˢ B ×ˢ C)

def local_log_height : ℝ :=
  (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
    (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def wedge_derivative_formula : ℝ :=
  (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
    (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
    (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def theta_value_entry_nonvanishing : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, exists_surjective_residue_map_1 P σ.n a = exists_surjective_residue_map_1 P σ.n a' → σ.F.r (a, c) (a', c))

def SiegelGeneratorStep : Prop := theta_value_entry_nonvanishing P A C τ₁ ∧ (τ₂.A' = ∅ ∨ theta_value_entry_nonvanishing P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def mul_volume_ball_le_lintegral_of_circle_average (f : RationalShadowApproximation K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def finite_place_condition_at_indices (ε : ℝ) : Prop := SiegelGeneratorStep P A C σ τ₁ τ₂ ∧
  σ.local_log_height P B C - mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (local_log_height P B C) ≤ ε * (σ.wedge_derivative_formula P B C - mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (wedge_derivative_formula P B C)) ∧
  (mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (wedge_derivative_formula P B C) < σ.wedge_derivative_formula P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def reindex_sum_matrix (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def reduction_of_canonical_height_hypotheses (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.reindex_sum_matrix C a p.2 < R₀)

def approximation_threshold (ε κ : ℝ) (R₀ : ℕ) : Prop := theta_value_entry_nonvanishing P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ exists_surjective_residue_map_1 P σ.n a = exists_surjective_residue_map_1 P σ.n a') ∧
  (#(σ.reduction_of_canonical_height_hypotheses B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : RationalShadowApproximation K, ¬ finite_place_condition_at_indices P A B C σ τ₁ τ₂ ε

end RationalShadowApproximation

def uniform_ideal_estimate (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q c = valuation_pow_degree_le_of_total_degree_le q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(valuation_pow_degree_le_of_total_degree_le q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end Corollaries_1.SumProduct_1
