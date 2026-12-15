module

public import P.PadicCoefficientPrecompEquiv_M65327

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def root_certificate_family (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → RootEnumerationCertificate := scale_root_certificates_2 A fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (f α)

structure CubicSplittingHeightData (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : endpoint_order_condition Pl h_arg_11590 σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc
  inv_sq_pos : 0 < η
  le_auxiliary_bound : 1 / 2 ≤ A
  generated_subring_le : A ≤ 1
  valuation_eval_le_one : ∀ α j, f α j ≤ m
  nat_abs_le_level_bound : m ≤ sc.n
  energy_gap_le_perturbed_norm_sq : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (root_certificate_family A f α).AffineRelationSystem m k₀ k₁
  zero_le_zero_eq : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  val_111 : e.AuxiliarySizeBounds a q
  primrec_two_pow_1 : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  truncated_coefficient_le : a ≤ 2
  scale_pow_le_current_index_1 : 3 ≤ k
  jet_submodule_le : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_height_le_small_pow : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  prime_measure_estimate_pos : 0 < t
  log_node_product_eq_sum : lam = k * (t : ℝ)
  scale_product_le_lambda : 16 * h ≤ lam
  le_of_maximal_lie_bound : (t : ℝ) ≤ h
  field_tower_derivation_property_of_uniformity : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  scale_power_mul_succ_le : 4 ≤ J
  abs_mul_symplectic_le : J ≤ sc.T
  varpi_nonneg : 0 ≤ ϖ
  varpi_sq_eq : ϖ ^ 2 = 10 * Real.log J / J

def ParametricSpecializationBounds (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def endpoint_root_certificate (e : endpoint_order_condition Pl h_arg_11590 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → RootEnumerationCertificate :=
  e.weighted_root_certificates (root_certificate_family A f) f (endpoint_order_condition.exists_scaled_comparison_maps h η lam)

def endpoint_scale_bound {σ Pl h_arg_11590 : Type} [Fintype σ] [Fintype Pl] (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : endpoint_order_condition Pl h_arg_11590 σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ - (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
