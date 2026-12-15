import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.BoundedCoefficientFamily_M44476
import P.ExistsIntegralAdjointSeparator_M11158
import P.NumberFieldLocalConditionHolds_M68368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem extend_five_tuple_eq {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus)
    (C : AddSubgroup (MarkedLabel l).toAffine.Point) : G.extend_five_tuple (has_deriv_at_matrix_subst l C) = V.characteristic_points l C := by
  funext i
  fin_cases i <;> rfl

def weierstrass_integrality_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (preserves_product_and_polynomial W) ≤ 6 * Module.finrank ℚ K

def effective_weierstrass_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ preserves_product_and_polynomial W) → (∑ᶠ S ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T n), g.eval (definable_exists_of_reindexing S)) ∈ preserves_product_and_polynomial W

def elliptic_reduction_condition : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (rat_adjoin_element lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.finite_place_absolute_value v (ι lam) ≠ 1 ∨ Core.finite_place_absolute_value v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          congruent_at_prime w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.finite_place_absolute_value w a ≤ 1 → Core.finite_place_absolute_value w (s a - a) < 1)

def weierstrass_integral_condition_1 : Prop :=
  ∀ (characteristic_locus h_arg_11088 : Type) [Field characteristic_locus] [Field h_arg_11088] [CharZero characteristic_locus] [CharZero h_arg_11088] [DecidableEq characteristic_locus]
    [DecidableEq h_arg_11088] (φ : characteristic_locus →+* h_arg_11088) (l : characteristic_locus)
    (m : (MarkedLabel l).toAffine.Point →+ (MarkedLabel (φ l)).toAffine.Point),
    (∀ (x y : characteristic_locus) (h : (MarkedLabel l).toAffine.Nonsingular x y),
        ∃ h' : (MarkedLabel (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      valuation_pow_degree_le_of_total_degree_le (φ l) (C.map m) = valuation_pow_degree_le_of_total_degree_le l C ∧ (∀ i, has_deriv_at_matrix_subst (φ l) (C.map m) i = φ (has_deriv_at_matrix_subst l C i)) ∧
        polynomial_ideal_point_set_condition (φ l) (C.map m) = (polynomial_ideal_point_set_condition l C).map φ ∧ V.recursive_weight_bound (φ l) (C.map m) = φ (V.recursive_weight_bound l C)

def weierstrass_reduction_condition_16 : Prop :=
  ∀ (characteristic_locus h_arg_11088 : Type) [Field characteristic_locus] [Field h_arg_11088] [CharZero characteristic_locus] [CharZero h_arg_11088] [DecidableEq characteristic_locus]
    [DecidableEq h_arg_11088] (φ : characteristic_locus →+* h_arg_11088) (l : characteristic_locus)
    (m : (MarkedLabel l).toAffine.Point →+ (MarkedLabel (φ l)).toAffine.Point),
    (∀ (x y : characteristic_locus) (h : (MarkedLabel l).toAffine.Nonsingular x y),
        ∃ h' : (MarkedLabel (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (MarkedLabel l).toAffine.Point) [Finite C],
      (valuation_pow_degree_le_of_total_degree_le (φ l) (C.map m) = valuation_pow_degree_le_of_total_degree_le l C ∧ (∀ i, has_deriv_at_matrix_subst (φ l) (C.map m) i = φ (has_deriv_at_matrix_subst l C i)) ∧
        polynomial_ideal_point_set_condition (φ l) (C.map m) = (polynomial_ideal_point_set_condition l C).map φ ∧ V.recursive_weight_bound (φ l) (C.map m) = φ (V.recursive_weight_bound l C)) ∧
      variable_degree_and_coeff_le (φ l) (C.map m) = φ (variable_degree_and_coeff_le l C) ∧ affine_height_le_of_pullback_vanishes (φ l) (C.map m) = φ (affine_height_le_of_pullback_vanishes l C) ∧
        homogeneous_quotient_span_eq_iff (φ l) (C.map m) = φ (homogeneous_quotient_span_eq_iff l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def weierstrass_reduction_condition_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → ∀ fr : Frame W,
      NumberField (AffineLieMorphism fr T) ∧ IsGalois ℚ (AffineLieMorphism fr T) ∧ (∀ x ∈ preserves_product_and_polynomial W, x ∈ AffineLieMorphism fr T) ∧
      ∀ fr' ∈ ({fr, fr.source_frame, fr.target_frame} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ AffineLieMorphism fr T) (iterated_bound_of_le : (MarkedLabel (⟨fr'.lam, hl⟩ : AffineLieMorphism fr T)).toAffine.Point),
          addOrderOf iterated_bound_of_le = N ∧ ((definable_exists_of_reindexing iterated_bound_of_le : AffineLieMorphism fr T) : AlgebraicClosure K) = definable_exists_of_reindexing (fr'.field_range_le_of_ratios_generate T) ∧
            ((derivation_expansion_with_integral_remainder iterated_bound_of_le : AffineLieMorphism fr T) : AlgebraicClosure K) = derivation_expansion_with_integral_remainder (fr'.field_range_le_of_ratios_generate T)

def analytic_polynomial_bound_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.source_frame, fr.target_frame} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)), Core.finite_place_absolute_value v (2 * (N : preserves_product_and_polynomial W)) = 1 →
        Core.finite_place_absolute_value v fr'.frame_polynomial_map < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α) ≠ 0 ∧ ∃ hγ : V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α) ∈ preserves_product_and_polynomial W,
          Core.finite_place_absolute_value v (⟨V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α), hγ⟩ : preserves_product_and_polynomial W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            affineHeight_1 (V.recursive_weight_bound fr'.lam (fr'.PeriodGrowthBounds N T α)) ≤ 2 * affineHeight_1 fr'.lam + 20 * Real.log (2 * N)

def analytic_polynomial_bound_1 : Prop :=
  analytic_polynomial_bound_2 → G.finite_place_polynomial_condition_1 → G.divisor_count_cube_bound_1 → G.dedekind_field_condition_51 → G.dedekind_field_condition_32 → G.ramification_bound_condition → G.exists_compatible_finite_place_valuation → G.discriminant_divisibility_condition → dedekind_weierstrass_condition_1

def sum_log_primes_le_frame_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → 5 ≤ N → ∀ (fr : Frame W) (coordinate_bilinear_form : ℕ), 1024 ≤ coordinate_bilinear_form →
      affineHeight_1 fr.lam ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.valuation_intertwining_error_le coordinate_bilinear_form < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (rat_adjoin_element fr.frame_polynomial_map) ∧
            ∀ v : HeightOneSpectrum (𝓞 (preserves_product_and_polynomial W)), (p : 𝓞 (preserves_product_and_polynomial W)) ∈ v.asIdeal →
              v.valuation (preserves_product_and_polynomial W) fr.frame_polynomial_map = 1 ∧ v.valuation (preserves_product_and_polynomial W) (1 - fr.frame_polynomial_map) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ))

def weierstrass_reduction_to_dedekind_condition : Prop := sum_log_primes_le_frame_bound → joint_observable_filtration → weierstrass_reduction_condition_4 → G.dedekind_field_condition_51 → G.exists_compatible_finite_place_valuation → weierstrass_dedekind_condition_3

def dedekind_weierstrass_condition_3 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
      SmoothHomogeneousPresentation W N T → is_admissible_complex_vector A B (Module.finrank ℚ K) ^ shifted_commutator_sandwich_eq_zero < N → ∀ fr : Frame W,
        fr.H ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) * (Core.valuation_intertwining_error_le (is_admissible_complex_vector A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def weierstrass_reduction_hypothesis_1 : Prop := weierstrass_integrality_condition → G.dedekind_domain_hypothesis → G.dedekind_field_condition_51 → dedekind_weierstrass_condition_1 → weierstrass_dedekind_condition_3 → dedekind_weierstrass_condition_3

def arithmetic_polynomial_condition_25 : Prop := G.automorphic_forms_1 → dedekind_weierstrass_condition_3 → curve_level_bound_of_weierstrass_height

end

end residue_matrix_condition_6.F
