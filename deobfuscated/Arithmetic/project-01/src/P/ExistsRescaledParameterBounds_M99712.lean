import P.FgAdjoinAndIsTranscendenceBasis_M03766

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g : ℕ}

theorem RationalMatrixFamilyBounds.localized_indicator_weight_sub_eq {M : ℕ} (h : RationalMatrixFamilyBounds g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem RationalMatrixFamilyBounds.exists_rescaled_parameter_bounds {M : ℕ} (h : RationalMatrixFamilyBounds g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem exists_admissible_scale_index (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12) {M : ℕ} (hM : RationalMatrixFamilyBounds g M) (c : FiniteRelationWitnesses g M) :
    ∃ z : (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) × (Fin 4 → FiniteRelationWitnesses g M) → ℂ, ∀ v ∈ weight_submonoid g, ∀ s t : ConjugatePeriodLattice g,
      relation_witness_compatible M c (specialize_integer_variables s) v * EvenAutomorphicFunctionConditions M 0 0 (specialize_integer_variables t) v * EvenAutomorphicFunctionConditions M 0 (fun i => c i) 1 v * adjoint_relation_of_local_coordinates M v =
      ∑ d, z d * (relation_witness_compatible M (d.2 0) (specialize_integer_variables ((1 / 2 : ℂ) • (s + t))) v * relation_witness_compatible M (d.2 1) (specialize_integer_variables ((1 / 2 : ℂ) • (s + t))) v *
        (relation_witness_compatible M (d.2 2) (specialize_integer_variables ((1 / 2 : ℂ) • (s - t))) v * relation_witness_compatible M (d.2 3) (specialize_integer_variables ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := scaled_ratio_mem_valuation_subring g M 0 0 hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds
  obtain ⟨map_zeta_ratio_inv_action, p1, h1⟩ := scaled_ratio_mem_valuation_subring g M 0 (fun i => c i) hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds
  have : ∀ a : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M × FiniteRelationWitnesses g M, ∃ Z : (Fin 4 → FiniteRelationWitnesses g M) → ℂ, ∀ v ∈ weight_submonoid g, ∀ s t : ConjugatePeriodLattice g,
      relation_witness_compatible M c (specialize_integer_variables s) v * (z0 a.1 * relation_witness_compatible M a.1 (specialize_integer_variables t) v) * (map_zeta_ratio_inv_action a.2.1 * relation_witness_compatible M a.2.1 1 v) * (z0 a.2.2 * relation_witness_compatible M a.2.2 1 v) =
      ∑ d, Z d * (relation_witness_compatible M (d 0) (specialize_integer_variables ((1 / 2 : ℂ) • (s + t))) v * relation_witness_compatible M (d 1) (specialize_integer_variables ((1 / 2 : ℂ) • (s + t))) v *
        (relation_witness_compatible M (d 2) (specialize_integer_variables ((1 / 2 : ℂ) • (s - t))) v * relation_witness_compatible M (d 3) (specialize_integer_variables ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * map_zeta_ratio_inv_action b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination relation_witness_compatible M c (specialize_integer_variables s) v * relation_witness_compatible M a (specialize_integer_variables t) v * relation_witness_compatible M b 1 v * relation_witness_compatible M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, int_109⟩ := analytic_polynomial_condition_holds_4 g M ![c, a, b, e] hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds fun i => by
        have shifted_commutator_sandwich_eq_zero := p0 a h.1.1 i
        have mul_106 := p1 b h.1.2 i
        have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * map_zeta_ratio_inv_action b * z0 e * Z d, fun v wed_100 s t => ?_⟩
      have k : relation_witness_compatible M c (specialize_integer_variables s) v * relation_witness_compatible M a (specialize_integer_variables t) v * relation_witness_compatible M b 1 v * relation_witness_compatible M e 1 v = _ := int_109 v wed_100 s t
      simp only [mul_assoc (z0 a * map_zeta_ratio_inv_action b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z int_109 using this
  refine ⟨fun d => Z d.1 d.2, fun v wed_100 s t => ?_⟩
  rw [Fintype.sum_prod_type, adjoint_relation_of_local_coordinates, h0 _ (bounded_correction_specialize exists_eq_of_mixed_moments t) v wed_100, h1 _ (one_satisfies_period_condition exists_eq_of_mixed_moments) v wed_100, h0 _ (one_satisfies_period_condition exists_eq_of_mixed_moments) v wed_100]
  simp only [← int_109 _ v wed_100 s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def period_form_pairing (w : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) (u : ConjugatePeriodLattice g) : ℂ := u ⬝ᵥ (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w
def configuration_relation_of_permutations (w : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) : ℂ := w ⬝ᵥ transfer_derivation_bounds M v *ᵥ w
def period_pairing_sequence (μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) (w : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) : ℕ → ℂ → ℂ := gaussian_twist_jet (configuration_relation_of_permutations M w v) (adjoint_relation_of_local_coordinates M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w)) v
def lattice_hermite_polynomial (w : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) : ℕ → ConjugatePeriodLattice g → ℂ
  | 0 => 1
  | 1 => period_form_pairing M w v
  | 2 => fun u => period_form_pairing M w v u ^ 2 - configuration_relation_of_permutations M w v * 1
  | 3 => fun u => period_form_pairing M w v u ^ 3 - 3 * configuration_relation_of_permutations M w v * period_form_pairing M w v u
  | _ + 4 => fun u => period_form_pairing M w v u ^ 4 - 6 * configuration_relation_of_permutations M w v * period_form_pairing M w v u ^ 2 + 3 * configuration_relation_of_permutations M w v ^ 2 * 1
variable {M}
theorem mixed_moment_expansion (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (w : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) : ∀ k, bounded_correction_condition (lattice_hermite_polynomial M w v k)
  | 0 => one_satisfies_period_condition exists_eq_of_mixed_moments
  | 1 => bounded_correction_dot exists_eq_of_mixed_moments _
  | 2 => bounded_correction_sub exists_eq_of_mixed_moments (bounded_correction_pow exists_eq_of_mixed_moments (bounded_correction_dot exists_eq_of_mixed_moments _) 2) (exp_condition_const exists_eq_of_mixed_moments _)
  | 3 => bounded_correction_sub exists_eq_of_mixed_moments (bounded_correction_pow exists_eq_of_mixed_moments (bounded_correction_dot exists_eq_of_mixed_moments _) 3) (hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (bounded_correction_dot exists_eq_of_mixed_moments _))
  | _ + 4 => period_condition_add exists_eq_of_mixed_moments (bounded_correction_sub exists_eq_of_mixed_moments (bounded_correction_pow exists_eq_of_mixed_moments (bounded_correction_dot exists_eq_of_mixed_moments _) 4) (hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (bounded_correction_pow exists_eq_of_mixed_moments (bounded_correction_dot exists_eq_of_mixed_moments _) 2)))
      (exp_condition_const exists_eq_of_mixed_moments _)

theorem hermite_polynomial_ratio (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) {μ : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (hμ : AnalyticLinearTransform μ) (w : ConjugatePeriodLattice g) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (k : ℕ)
    (hk : k < 5) : period_pairing_sequence M μ w v k 0 = μ (lattice_hermite_polynomial M w v k) v / adjoint_relation_of_local_coordinates M v := by
  have y : bounded_correction_condition (period_form_pairing M w v) := bounded_correction_dot exists_eq_of_mixed_moments _
  have c := fun z => exp_condition_const (g := g) exists_eq_of_mixed_moments z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [period_pairing_sequence, gaussian_twist_jet, lattice_hermite_polynomial, o]
  · simp only [period_pairing_sequence, gaussian_twist_jet, lattice_hermite_polynomial]; simp; rfl
  · simp only [lattice_hermite_polynomial]
    rw [hμ.sub' exists_eq_of_mixed_moments wed_100 (bounded_correction_pow exists_eq_of_mixed_moments y 2) (c _), hμ.coeff_mul_sub_extremes_mem]
    simp only [period_pairing_sequence, gaussian_twist_jet, period_form_pairing]; simp [sub_eq_add_neg]
  · simp only [lattice_hermite_polynomial]
    rw [hμ.sub' exists_eq_of_mixed_moments wed_100 (bounded_correction_pow exists_eq_of_mixed_moments y 3) (hasse_deriv_mul exists_eq_of_mixed_moments (c _) y), hμ.coeff_mul_sub_extremes_mem]
    simp only [period_pairing_sequence, gaussian_twist_jet]; simp [sub_eq_add_neg]; rfl
  · simp only [lattice_hermite_polynomial]
    rw [hμ.add' wed_100 (bounded_correction_sub exists_eq_of_mixed_moments (bounded_correction_pow exists_eq_of_mixed_moments y 4) (hasse_deriv_mul exists_eq_of_mixed_moments (c _) (bounded_correction_pow exists_eq_of_mixed_moments y 2))) (c _),
      hμ.sub' exists_eq_of_mixed_moments wed_100 (bounded_correction_pow exists_eq_of_mixed_moments y 4) (hasse_deriv_mul exists_eq_of_mixed_moments (c _) (bounded_correction_pow exists_eq_of_mixed_moments y 2)), hμ.coeff_mul_sub_extremes_mem, hμ.coeff_mul_sub_extremes_mem]
    simp only [period_pairing_sequence, gaussian_twist_jet, period_form_pairing]; simp [sub_eq_add_neg]

theorem period_pairing_eq_sum (w : ConjugatePeriodLattice g) (v : invariant_forms_submodule g) (u : ConjugatePeriodLattice g) : period_form_pairing M w v u = ∑ i, w i * invariant_form_period M v i u := by
  rw [period_form_pairing, dotProduct_mulVec, dotProduct_comm]; rfl

theorem automorphic_norm_ne_zero_1 (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) (c : power_series_order_ideal g → ℕ) : EvenAutomorphicFunctionConditions M 0 c 1 v ≠ 0 := by
  simpa [eval_product_coeff_relation] using ((eval_sum_smul_basis g M hM).2.2 v wed_100).1 none none c

theorem hermite_norm_vanishes (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) (w : ConjugatePeriodLattice g) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) :
    EvenAutomorphicFunctionConditions M 0 0 (lattice_hermite_polynomial M w v 2) v = 0 := by
  have hH := mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100
  have f := automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0
  have h0 : adjoint_relation_of_local_coordinates M v ≠ 0 := automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0
  set W := (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => period_form_pairing M w v u ^ 2) = fun u : ConjugatePeriodLattice g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [period_form_pairing, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : configuration_relation_of_permutations M w v = W ⬝ᵥ local_number_field_estimate M v *ᵥ W := by
    rw [configuration_relation_of_permutations, transfer_derivation_bounds, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [lattice_hermite_polynomial]
  rw [f.sub' exists_eq_of_mixed_moments hH (bounded_correction_pow exists_eq_of_mixed_moments (show bounded_correction_condition (period_form_pairing M w v) from bounded_correction_dot exists_eq_of_mixed_moments _) 2) (exp_condition_const exists_eq_of_mixed_moments _), f.coeff_mul_sub_extremes_mem, e1,
    f.pol_100 exists_eq_of_mixed_moments hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => hasse_deriv_mul exists_eq_of_mixed_moments (bounded_correction_coordinate exists_eq_of_mixed_moments p.1) (bounded_correction_coordinate exists_eq_of_mixed_moments p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * adjoint_relation_of_local_coordinates M v
  simp only [dotProduct, mulVec, local_number_field_estimate, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem hermite_witness_compatible (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) (w : ConjugatePeriodLattice g) (c : FiniteRelationWitnesses g M) (k : ℕ) (hk : k < 5) :
    PadicComplexValuation (normalized_coordinate_ratio M) 90 fun v => relation_witness_compatible M c (lattice_hermite_polynomial M w v k) v / adjoint_relation_of_local_coordinates M v := by
  let a : FiniteRelationWitnesses g M → ℕ → invariant_forms_submodule g → ℂ := fun c k v => period_pairing_sequence M (relation_witness_compatible M c) w v k 0
  have complex_linear_part_basis : ∀ c k, k < 5 → ∀ v ∈ ReductionCompatible g, a c k v = relation_witness_compatible M c (lattice_hermite_polynomial M w v k) v / adjoint_relation_of_local_coordinates M v := fun c k hk v wed_100 =>
    hermite_polynomial_ratio exists_eq_of_mixed_moments (analytic_relation_transform exists_eq_of_mixed_moments M c) w (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) k hk
  have a0 : ∀ c, PadicComplexValuation (normalized_coordinate_ratio M) 1 (a c 0) := fun c => (PadicComplexValuation.exists_complex_lattice_realization (φ := normalized_coordinate_ratio M) (Sum.inl c)).congr fun v wed_100 => complex_linear_part_basis c 0 (by norm_num) v wed_100
  have a1 : ∀ c, PadicComplexValuation (normalized_coordinate_ratio M) 1 (a c 1) := fun c =>
    (PadicComplexValuation.pol_100 Finset.univ fun i => (PadicComplexValuation.exists_complex_lattice_realization (φ := normalized_coordinate_ratio M) (.inr (.inl (c, i)))).coeff_mul_sub_extremes_mem (w i)).congr fun v wed_100 => by
      rw [complex_linear_part_basis c 1 (by norm_num) v wed_100, lattice_hermite_polynomial, funext (period_pairing_eq_sum w v), (analytic_relation_transform exists_eq_of_mixed_moments M c).pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) _ _ (period_bounded_correction exists_eq_of_mixed_moments M v),
        Finset.sum_div]
      simp only [normalized_coordinate_ratio, mul_div_assoc]
  have K : ∀ c, ∃ z : (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) × (Fin 4 → FiniteRelationWitnesses g M) → ℂ, ∀ v ∈ ReductionCompatible g,
      let G := fun (d : _ × (Fin 4 → FiniteRelationWitnesses g M)) k => thi_100 (period_pairing_sequence M (relation_witness_compatible M (d.2 0)) w v) (period_pairing_sequence M (relation_witness_compatible M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → FiniteRelationWitnesses g M)) k => thi_100 (period_pairing_sequence M (relation_witness_compatible M (d.2 2)) w v) (period_pairing_sequence M (relation_witness_compatible M (d.2 3)) w v) k 0
      let r := normalized_coordinate_ratio M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := exists_admissible_scale_index exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring analytic_polynomial_condition_holds_4 hM c
    refine ⟨z, fun v wed_100 => ?_⟩
    have hH := mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100
    have h0 : adjoint_relation_of_local_coordinates M v ≠ 0 := automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0
    have h1 := automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 fun i => c i
    have ch : ∀ {μ}, AnalyticLinearTransform μ → ScaledLaurentMonomialData (period_pairing_sequence M μ w v) 4 := fun f => ScaledLaurentMonomialData.gaussian_twist_jet _ _ fun k x => f.gen _ k v hH x
    have eq_zero_of_forall_lie_eq_zero := fun c => ch (analytic_relation_transform exists_eq_of_mixed_moments M c)
    obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := addition_formula_derivatives z (EvenAutomorphicFunctionConditions M 0 (fun i => c i) 1 v / adjoint_relation_of_local_coordinates M v) (eq_zero_of_forall_lie_eq_zero c) (ch (automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0))
      (fun d => (eq_zero_of_forall_lie_eq_zero (d.2 0)).thi_100 (eq_zero_of_forall_lie_eq_zero (d.2 1))) (fun d => (eq_zero_of_forall_lie_eq_zero (d.2 2)).thi_100 (eq_zero_of_forall_lie_eq_zero (d.2 3)))
      (by rw [hermite_polynomial_ratio exists_eq_of_mixed_moments (automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [hermite_polynomial_ratio exists_eq_of_mixed_moments (automorphic_norm_analytic exists_eq_of_mixed_moments hM 0 0) w hH 2 (by norm_num), hermite_norm_vanishes exists_eq_of_mixed_moments eval_sum_smul_basis hM w wed_100, zero_div]) fun s t => by
        have q := hz v hH (s • (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w) (t • (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-configuration_relation_of_permutations M w v * s ^ 2 / 2) * exp (-configuration_relation_of_permutations M w v * t ^ 2 / 2) =
            exp (-configuration_relation_of_permutations M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-configuration_relation_of_permutations M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, period_pairing_sequence M μ w v 0 x = exp (-configuration_relation_of_permutations M w v * x ^ 2 / 2) * μ (specialize_integer_variables (x • (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ w)) v / adjoint_relation_of_local_coordinates M v :=
          fun μ x => by simp only [period_pairing_sequence, gaussian_twist_jet, pow_zero, one_mul]; rfl
        simp only [thi_100, e0]
        calc _ = exp (-configuration_relation_of_permutations M w v * s ^ 2 / 2) * exp (-configuration_relation_of_permutations M w v * t ^ 2 / 2) / adjoint_relation_of_local_coordinates M v ^ 4 * (_ * _ * _ * adjoint_relation_of_local_coordinates M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (EvenAutomorphicFunctionConditions M 0 (fun i => c i) 1 v / adjoint_relation_of_local_coordinates M v) = y → x = y * normalized_coordinate_ratio M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [normalized_coordinate_ratio, eval_product_coeff_relation, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ mul_106, r _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (scaled_product_le_scaled_sq.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, PadicComplexValuation (normalized_coordinate_ratio M) 5 (a c 2) := fun c =>
    ((PadicComplexValuation.pol_100 _ fun d => ((g1 _ _).mul (g1 _ _)).coeff_mul_sub_extremes_mem (z c d)).mul (PadicComplexValuation.exists_complex_lattice_realization _)).congr fun v wed_100 => (hz c v wed_100).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).coeff_mul_sub_extremes_mem 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, PadicComplexValuation (normalized_coordinate_ratio M) 9 (a c 3) := fun c =>
    ((PadicComplexValuation.pol_100 _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).coeff_mul_sub_extremes_mem _).coeff_mul_sub_extremes_mem (z c d)).mul (PadicComplexValuation.exists_complex_lattice_realization _)).congr
      fun v wed_100 => (hz c v wed_100).2.1
  have lift_compatibility_of_intertwining := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).coeff_mul_sub_extremes_mem 3).mono).add
    (((a1 c).mul (a2 d)).coeff_mul_sub_extremes_mem 3).mono).add ((a0 c).mul (a3 d))
  have le_one_sub_inv_mul : PadicComplexValuation (normalized_coordinate_ratio M) 13 (a c 4) :=
    ((PadicComplexValuation.pol_100 _ fun d => (((((lift_compatibility_of_intertwining _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).coeff_mul_sub_extremes_mem 2)).add
      ((g1 _ _).mul (lift_compatibility_of_intertwining _ _))).coeff_mul_sub_extremes_mem _).coeff_mul_sub_extremes_mem (z c d)).mul (PadicComplexValuation.exists_complex_lattice_realization _)).congr fun v wed_100 => (hz c v wed_100).2.2
  refine PadicComplexValuation.congr ?_ fun v wed_100 => (complex_linear_part_basis c k hk v wed_100).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, le_one_sub_inv_mul.mono]

theorem analytic_polynomial_of_matrix_bounds_1 : analytic_growth_condition_22 := by
  intro exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring analytic_polynomial_condition_holds_4 eval_sum_smul_basis g M hM c i j k l
  have cont_diff_and_polynomial_of_linear_generators : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → ConjugatePeriodLattice g) (F : invariant_forms_submodule g → ConjugatePeriodLattice g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * lattice_hermite_polynomial M (w r) v m u) → PadicComplexValuation (normalized_coordinate_ratio M) 90 fun v => relation_witness_compatible M c (F v) v / adjoint_relation_of_local_coordinates M v :=
    fun n m z w F hm e => (PadicComplexValuation.pol_100 Finset.univ fun r => (hermite_witness_compatible exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring analytic_polynomial_condition_holds_4 eval_sum_smul_basis hM (w r) c m hm).coeff_mul_sub_extremes_mem (z r)).congr fun v wed_100 => by
      rw [funext (e v), (analytic_relation_transform exists_eq_of_mixed_moments M c).pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) _ _ fun r => mixed_moment_expansion exists_eq_of_mixed_moments (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → ConjugatePeriodLattice g := fun i => Pi.single i 1
  have mixed_anticommutator_eq_scaled_delta : ∀ v i u, u ⬝ᵥ (transpose_pair_matrix_mul_self M v)⁻¹ *ᵥ e i = invariant_form_period M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, invariant_form_period]
  have h1 : ∀ v i j, e i ⬝ᵥ transfer_derivation_bounds M v *ᵥ e j = transfer_derivation_bounds M v i j := fun v i j => by simp [e]
  refine ⟨cont_diff_and_polynomial_of_linear_generators 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    cont_diff_and_polynomial_of_linear_generators 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    cont_diff_and_polynomial_of_linear_generators 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, lattice_hermite_polynomial, period_form_pairing, configuration_relation_of_permutations, twm_100, analytic_tensor_entry, invariant_period_coefficient, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, mixed_anticommutator_eq_scaled_delta, h1, transfer_derivation_symmetric M v i j, transfer_derivation_symmetric M v i k,
      transfer_derivation_symmetric M v i l, transfer_derivation_symmetric M v j k, transfer_derivation_symmetric M v j l, transfer_derivation_symmetric M v k l]
    ring

end PolynomialMatrix_4.P
