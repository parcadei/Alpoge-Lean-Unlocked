import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.BoundedCoefficientFamily_M44476
import P.SmoothHomogeneousPresentation_M77948
import P.DifferentialGeneratingSystem_M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

abbrev LocalScaleSystem : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : LocalScaleSystem →+* F := (aeval x).toRingHom

def local_scale_system : LocalScaleSystem := fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0

def local_scale_at (b : Y) : LocalScaleSystem := bind₁ integral_coordinate_polynomial b

def local_scale_system_1 (μ c : ℕ) : LocalScaleSystem :=
  C (μ.factorial : ℤ) * local_scale_system ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * weighted_auxiliary_polynomial μ (residue_matrix_condition_6.M.triple_index_map_2 i)

def local_scale_polynomial (μ T c : ℕ) : Polynomial LocalScaleSystem :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        local_scale_at ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i)))) * Polynomial.X ^ (j - μ - 1)

def polynomial_map_of_coefficients {F : Type*} [CommRing F] (subset_polynomial : Polynomial LocalScaleSystem) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), ev x (subset_polynomial.coeff n) * u ^ n * v ^ (subset_polynomial.natDegree - n)

def local_scale_comparison_1 (z : ℕ) (f g : LocalScaleSystem) : Prop :=
  ∃ A B : LocalScaleSystem, A.vars ⊆ digit_indices z ∧ B.vars ⊆ digit_indices z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ digit_indices (z - 1)

def local_scale_polynomial_1 (lam : Fin 10 → LocalScaleSystem) (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem) :
    Polynomial LocalScaleSystem :=
  Polynomial.C (C (((T' + μ).factorial ^ subset_polynomial.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (subset_polynomial.natDegree + 1),
      Polynomial.C (subset_polynomial.coeff (subset_polynomial.natDegree - i) *
          C (((T' + μ).factorial ^ (subset_polynomial.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)) ^ i

def modified_coordinate_tuple {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (triangular_coordinate_shear j c i)

def update_local_scales_1 (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → LocalScaleSystem) : Fin 10 → LocalScaleSystem :=
  fun i => bind₁ (finite_polynomial_system_estimate j c) (P i)

def update_local_scales (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → LocalScaleSystem) : Fin 10 → LocalScaleSystem :=
  fun i => bind₁ mu (triangular_coordinate_shear j c i)

def finite_scale_index : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → LocalScaleSystem), 1024 ≤ δ → coordinate_polynomial_relations x z δ ξ lam mu m →
    (∀ i, coefficient_complexity (lam i) ≤ 2 ^ δ ∧ coefficient_complexity (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m j) ≤ 2 ^ δ) →
    ∀ (derivation_coordinate_eq_sum deriv_eq_sub_base_value : Fin 10) (c1 c2 : Fin 10 → ℕ), derivation_coordinate_eq_sum.val < z → deriv_eq_sub_base_value.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      coordinate_polynomial_relations x z δ (modified_coordinate_tuple derivation_coordinate_eq_sum c1 ξ) (update_local_scales_1 derivation_coordinate_eq_sum c1 lam) (update_local_scales derivation_coordinate_eq_sum c1 mu) (update_local_scales_1 derivation_coordinate_eq_sum c1 m) ∧
      coordinate_polynomial_relations x z δ (modified_coordinate_tuple deriv_eq_sub_base_value c2 (modified_coordinate_tuple derivation_coordinate_eq_sum c1 ξ)) (update_local_scales_1 deriv_eq_sub_base_value c2 (update_local_scales_1 derivation_coordinate_eq_sum c1 lam))
        (update_local_scales deriv_eq_sub_base_value c2 (update_local_scales derivation_coordinate_eq_sum c1 mu)) (update_local_scales_1 deriv_eq_sub_base_value c2 (update_local_scales_1 derivation_coordinate_eq_sum c1 m))

def integral_denominator_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → LocalScaleSystem),
    1024 ≤ δ → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m →
    ∀ (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField), cyclotomic_coordinate_condition z δ ξ m η →
      ∃ N : Polynomial LocalScaleSystem, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ scaled_adjoint_representation_bound δ ∧
        (∀ i, (N.coeff i).vars ⊆ digit_indices z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          coefficient_complexity (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (cyclotomic_polynomial_value lam η) = 0

def scale_separation_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial LocalScaleSystem) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.finite_place_absolute_value w t < 1 ∧
      Core.finite_place_absolute_value w ((N.map (ev ξ)).eval t) ≤ Core.finite_place_absolute_value w t) →
    ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def dedekind_extension_hypothesis_4 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → LocalScaleSystem)
    (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField), cyclotomic_coordinate_condition z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : CyclotomicBaseField) (d : Fin 10 → Derivation ℚ CyclotomicBaseField CyclotomicBaseField),
    (∀ i : Fin 10, i.val < z → derivation_coordinate_condition z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ is_compatible_lie_extension : LocalScaleSystem, is_compatible_lie_extension.vars ⊆ digit_indices z → 0 < is_compatible_lie_extension.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ is_compatible_lie_extension.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        polynomial_variable_condition_1 w (bind₁ (finite_polynomial_system_estimate w c) is_compatible_lie_extension) ∧
        ∀ d' : Derivation ℚ CyclotomicBaseField CyclotomicBaseField, derivation_coordinate_condition z (fun i => aeval η (triangular_coordinate_shear w c i)) d' w → d' l ≠ 0

def dedekind_place_condition_20 : Prop :=
  ∀ (exists_integral_lift_of_integer K : Type) [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K] (σ : K),
    Transcendental exists_integral_lift_of_integer σ → FiniteDimensional (IntermediateField.adjoin exists_integral_lift_of_integer {σ}) K →
    ∀ (N : Polynomial exists_integral_lift_of_integer) (ρ integral_exponent_matrix : ℕ), N ≠ 0 → N.natDegree ≤ integral_exponent_matrix →
      Module.finrank (IntermediateField.adjoin exists_integral_lift_of_integer {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, uniformizer_condition_2 (κ := exists_integral_lift_of_integer) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ integral_exponent_matrix * ρ

def number_field_ideal_bound_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x local_scale_system ≠ 0 →
      (∀ j, 0 < nu j (aeval x local_scale_system) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (weighted_auxiliary_polynomial μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (local_scale_system_1 μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (local_scale_system_1 μ c)) = min (nu j (aeval x local_scale_system ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (weighted_auxiliary_polynomial μ i))) ∧
          nu j (aeval x (local_scale_system_1 μ c)) ≤ nu j (aeval x local_scale_system ^ μ)

def exists_minor_with_bounded_coordinates_1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → LocalScaleSystem),
    1024 ≤ δ → ∀ (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField), cyclotomic_coordinate_condition z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ is_compatible_lie_extension : LocalScaleSystem, polynomial_variable_condition_1 w is_compatible_lie_extension → is_compatible_lie_extension.totalDegree ≤ δ ^ 14 →
    cyclotomic_polynomial_value lam η ≠ 0 →
    (∀ (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π →
      0 < nu (cyclotomic_polynomial_value lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (weighted_auxiliary_polynomial (valuation_degree_cutoff δ) i)) / ((valuation_degree_cutoff δ).factorial : CyclotomicBaseField)) ≤
          (((valuation_degree_cutoff δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π →
        0 < nu (aeval η is_compatible_lie_extension) →
          nu (aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c))) = min (nu (cyclotomic_polynomial_value lam η ^ (valuation_degree_cutoff δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (weighted_auxiliary_polynomial (valuation_degree_cutoff δ) i)))) ∧
            nu (aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c))) ≤ nu (cyclotomic_polynomial_value lam η ^ valuation_degree_cutoff δ)

def log_product_ratio_le_matrix_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → LocalScaleSystem), 1024 ≤ δ → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m →
    ∀ (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (η : Fin 10 → CyclotomicBaseField), cyclotomic_coordinate_condition z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ is_compatible_lie_extension : LocalScaleSystem, polynomial_variable_condition_1 w is_compatible_lie_extension → is_compatible_lie_extension.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → cyclotomic_polynomial_value lam η ≠ 0 → aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c)) ≠ 0 →
    (∀ (nu : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField), uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π →
      0 < nu (aeval η is_compatible_lie_extension) →
        nu (aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c))) ≤ nu (cyclotomic_polynomial_value lam η ^ valuation_degree_cutoff δ)) →
    ∃ subset_polynomial : Polynomial LocalScaleSystem,
      (∀ n, (subset_polynomial.coeff n).vars ⊆ digit_indices z) ∧ (∀ n ≤ subset_polynomial.natDegree, (subset_polynomial.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), coefficient_complexity (subset_polynomial.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      polynomial_map_of_coefficients subset_polynomial η (cyclotomic_polynomial_value lam η ^ valuation_degree_cutoff δ) (aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c))) = 0 ∧
      local_scale_comparison_1 z is_compatible_lie_extension subset_polynomial.leadingCoeff

def sum_finite_place_le_height : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ is_compatible_lie_extension exi_122 : LocalScaleSystem, polynomial_variable_condition_1 w is_compatible_lie_extension → is_compatible_lie_extension.totalDegree ≤ δ ^ 14 →
    coefficient_complexity is_compatible_lie_extension ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    exi_122.vars ⊆ digit_indices z → exi_122.totalDegree ≤ δ ^ 43 → coefficient_complexity exi_122 ≤ 2 ^ (δ ^ 892) → local_scale_comparison_1 z is_compatible_lie_extension exi_122 →
      ∃ α β' : LocalScaleSystem, α.vars ⊆ digit_indices z ∧ β'.vars ⊆ digit_indices z ∧ α * is_compatible_lie_extension + β' * exi_122 ≠ 0 ∧
        (α * is_compatible_lie_extension + β' * exi_122).vars ⊆ digit_indices (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * is_compatible_lie_extension + β' * exi_122).totalDegree ≤ δ ^ 62 ∧
        coefficient_complexity α ≤ 2 ^ (δ ^ 1530) ∧ coefficient_complexity β' ≤ 2 ^ (δ ^ 1530) ∧
        coefficient_complexity (α * is_compatible_lie_extension + β' * exi_122) ≤ 2 ^ (δ ^ 1530)

def finite_place_local_scale_error_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.local_taylor_congruence w y q (T' + μ) →
      Core.finite_place_absolute_value w (((T' + μ).factorial : F) * aeval (coordinate_combination y q) (local_scale_system_1 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (local_scale_polynomial μ (T' + μ) c).eval₂ (ev (coordinate_combination y q)) (q 0 - y 0)) ≤
        Core.finite_place_absolute_value w (q 0 - y 0) ^ T'

def finite_place_local_scale_eval_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → LocalScaleSystem), (∀ i, aeval ξ (lam i) = coordinate_combination y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      polynomial_map_of_coefficients subset_polynomial ξ ((q 0 - y 0) ^ μ) (aeval (coordinate_combination y q) (local_scale_system_1 μ c)) = 0 →
      Core.finite_place_absolute_value w (((T' + μ).factorial : F) * aeval (coordinate_combination y q) (local_scale_system_1 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (local_scale_polynomial μ (T' + μ) c).eval₂ (ev (coordinate_combination y q)) (q 0 - y 0)) ≤
        Core.finite_place_absolute_value w (q 0 - y 0) ^ T' →
      Core.finite_place_absolute_value w (((local_scale_polynomial_1 lam μ T' c N subset_polynomial α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.finite_place_absolute_value w (q 0 - y 0) ^ T'

def arithmetic_ideal_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → LocalScaleSystem), 1024 ≤ K → K ≤ δ → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem), c ≤ 3 * δ ^ 24 →
      polynomial_variable_condition_1 w (N.coeff 0) → N.natDegree ≤ scaled_adjoint_representation_bound δ →
      (∀ i, (N.coeff i).vars ⊆ digit_indices z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        coefficient_complexity (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (subset_polynomial.coeff n).vars ⊆ digit_indices z) → (∀ n ≤ subset_polynomial.natDegree, (subset_polynomial.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), coefficient_complexity (subset_polynomial.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ digit_indices z → β'.vars ⊆ digit_indices z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      coefficient_complexity α ≤ 2 ^ (δ ^ 1530) → coefficient_complexity β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * subset_polynomial.leadingCoeff).vars ⊆ digit_indices (z - 1) →
      0 < (α * N.coeff 0 + β' * subset_polynomial.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * subset_polynomial.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' padic_field_derivation : ℕ, 1 ≤ padic_field_derivation ∧ T' = K * padic_field_derivation ∧ T' ≤ δ ^ 673 ∧
        ∃ ThetaLevelHypotheses : LocalScaleSystem, ThetaLevelHypotheses ≠ 0 ∧ ThetaLevelHypotheses.vars ⊆ digit_indices z ∧ ThetaLevelHypotheses.totalDegree ≤ padic_field_derivation ∧
          BoundedCoefficientFamily (bind₁ (triangular_coordinate_shear w c1) ThetaLevelHypotheses) (reindexed_weighted_element δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.finite_place_absolute_value p (((local_scale_polynomial_1 lam (valuation_degree_cutoff δ) T' c N subset_polynomial α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.finite_place_absolute_value p (q 0 - y 0) ^ T' →
            Core.finite_place_absolute_value p (aeval ξ ThetaLevelHypotheses) ≤ Core.finite_place_absolute_value p (q 0 - y 0) ^ T'

def dedekind_valuation_condition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → LocalScaleSystem), polynomial_pair_degree_condition_1 δ lam mu → (∀ i, aeval ξ (lam i) = coordinate_combination y q i) →
    ∀ (K padic_field_derivation T' : ℕ) (ThetaLevelHypotheses : LocalScaleSystem) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ padic_field_derivation → T' = K * padic_field_derivation → ThetaLevelHypotheses.totalDegree ≤ padic_field_derivation → BoundedCoefficientFamily ThetaLevelHypotheses (reindexed_weighted_element δ) →
      aeval ξ ThetaLevelHypotheses ≠ 0 → (∀ w ∈ S, Core.finite_place_absolute_value w (aeval ξ ThetaLevelHypotheses) ≤ Core.finite_place_absolute_value w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.paired_coordinate_vector y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (reindexed_weighted_element δ : ℝ)

def dedekind_integrality_condition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Num_100 y → Num_100 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → LocalScaleSystem),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → coordinate_polynomial_relations (coordinate_combination y q) z δ ξ lam mu m → DifferentialCoordinateSystem z δ ξ →
      (∀ i, coefficient_complexity (lam i) ≤ 2 ^ δ ∧ coefficient_complexity (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → coefficient_complexity (m j) ≤ 2 ^ δ) →
        affineHeight_1 (y 0) ≤ (Core.valuation_intertwining_error_le K : ℝ) ∨ Core.IntegralMatrixWitness y (Core.valuation_intertwining_error_le K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.valuation_intertwining_error_le K, Core.local_taylor_congruence w y q T) →
            ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.paired_coordinate_vector y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.valuation_intertwining_error_le K : ℝ)

theorem core_of_block_and_integrality (h2 : double_block_equiv) (h5 : dedekind_integrality_condition_5) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, h_le_6700, h_loc_19991, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (coordinate_combination y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m h_le_6700 h_loc_19991 hS hG hlm hm

end

end residue_matrix_condition_6.X
