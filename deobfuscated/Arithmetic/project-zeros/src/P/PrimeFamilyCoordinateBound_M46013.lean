module

public import P.CoordinateExtensionVectorEstimate_M66060
public import P.SpecialLinearModulusExtension_M99075
public import P.FiltrationEstimateOfIndep_M80442
public import P.LiftNegLift_M97558

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_family_coordinate_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : prime_family_estimate ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_ne_zero_406 : q₃ = q₂ * m) (h_loc_15676 : ContainsSpecialLinear_1 ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_arg_3372 : EncodingSizeBounds ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (wed_100 : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D q₂)
    (U : κ × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D m) (hZU : siegel_uniformization_1 (exi_114 (fun o ν => Z ν o) fun o ν => U ν o))
    (matrix_reindex_condition : FilteredNilpotentGenerators) (h_le_3745 : matrix_reindex_condition.Is fun o ν => U ν o) (hoff : matrix_reindex_condition.filtered_generator_condition fun o ν => Z ν o) (ϱ : ℝ≥0)
    (h_le_309 : (ϱ : ℝ) ≤ S) (h_loc_1054 : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → characteristic_locus → ZMod ((P : ℕ) ^ n),
      com_125.prime_power_residue_condition_1 (local_component_lifting S) E' (fun ν => Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (residue_coordinate_map w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
        w.prime_power_approximation_1 P n (local_component_lifting S) E (fun ν => w.conjugate_integer_family 1 (Z ν)) →
        dist (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) matrix_reindex_condition ϱ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun ν => A ν.1 ν.2.1) E'))
          (galois_residue_profile w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, h_mem_738, h_le_6114⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, h_loc_3372, hX, hH⟩ := prime_power_residue_condition_1.special_linear_modulus_extension hreg h_ne_zero_406 h_loc_15676 hm h_arg_3372 v wed_100 Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := FieldMeasureNormalization.modulus_extension_card_bound hreg h_ne_zero_406 h_mem_738 h_loc_15676 h_arg_3372 v Z U hZU matrix_reindex_condition h_le_3745 hoff hP F₀ Q h_loc_3372 hX A
    (hSt P hP).1 ϱ h_le_309 (h_loc_1054 P hP) ψ
  have h2 := RootEnumerationCertificate.galois_special_linear_bound hreg hcard h_loc_15676 hP (h_le_6114 P hP) Z F₀ Q U h_loc_3372 hX v A (hSt P hP).1 ϱ h_le_309
    (h_loc_1054 P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have integral_polynomial_hypothesis_of_aux_conditions : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h_loc_12645 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have h_le_2749 : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [integral_polynomial_hypothesis_of_aux_conditions, h_loc_12645]
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9
