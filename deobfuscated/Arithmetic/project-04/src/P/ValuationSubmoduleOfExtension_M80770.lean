import P.ScaleDominates_M61470
import P.ValuationFieldComparison_M32200
import P.EventuallyReduceMulSpanPow_M03530
set_option autoImplicit false

namespace UniformPoints_1.UniformValuationBounds.C
open Set UniformBounds_1.RestrictedValuations.SiegelGeneratorStep
open UniformBounds_1 (ht exists_residue_specialization)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
theorem valuation_submodule_of_extension (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (hres : UniformBounds_1.analytic_map_differential_bound) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformPoints_1.C.scaled_span_power_containment := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ exists_injective_matrix_extension lo cs f exists_monic_division_degree_bound un hw f' 𝒱 I Θ y h F ι _ _ _ x polynomial_family_relation_of_det_bound uy exists_theta_ne_zero hF
  obtain ⟨t, exists_unique_adic_variable_lift⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => exists_unique_adic_variable_lift ▸ one_pos.trans_le (le_max_left _ _)
  have exists_nonarchimedean_product_approximation : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, exists_unique_adic_variable_lift]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← exists_unique_adic_variable_lift]
  have mixed_anticommutator_eq_scaled_delta : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have h_ne_zero_998 : Θ ≠ 0 := fun e => exists_theta_ne_zero ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨exists_residue_specialization φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (mixed_anticommutator_eq_scaled_delta.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => exists_nonarchimedean_product_approximation U j, (exists_nonarchimedean_product_approximation I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d eventually_eq_of_equal_invariants n0 weighted_product_pos_and_bound γ hγ ⟨a, p, complex_linear_part_basis⟩ ⟨b, q, antilinear_part_eq⟩
  obtain ⟨e1, e2, spe_100⟩ := hypersurface_bound_of_jacobian (v := v) (fun i e => eventually_eq_of_equal_invariants (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (eval_complexity_bound Δ v) exists_theta_ne_zero r
  have signed_coordinate_weight : ReductionCompatible φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have norm_leading_coeff_mul_le : ReductionCompatible φ (b : L) _ := ⟨b.2, antilinear_part_eq⟩
  obtain ⟨m, hm, am⟩ := valuation_field_comparison_6 dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition lim hres ε exists_injective_matrix_extension lo cs f exists_monic_division_degree_bound un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) eventually_eq_of_equal_invariants n0 weighted_product_pos_and_bound hγ
    (by rw [e1]; exact ⟨a.2, complex_linear_part_basis⟩) (by rw [e1, ← e2, mul_left_comm]; exact norm_leading_coeff_mul_le.mul signed_coordinate_weight)
  have matrix_map_mul_1 := reduction_compatible_div lo hm signed_coordinate_weight exists_theta_ne_zero
  rw [mul_div_mul_left _ _ un.1, spe_100] at matrix_map_mul_1
  have local_polynomial := polynomial_family_relation_of_det_bound I (.inl rfl)
  refine ⟨⟨_, matrix_map_mul_1.1⟩, ⟨fun U k => ?_, evr_100 finite_bound_of_analytic_condition f local_polynomial.1 h_ne_zero_998 local_polynomial.2 (am I local_polynomial.1) (mul_pos (pow_pos (one_pos.trans mixed_anticommutator_eq_scaled_delta) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, matrix_map_mul_1.2⟩
  · have number_field_pair_height := polynomial_family_relation_of_det_bound U (.inr k)
    exact blm_100 finite_bound_of_analytic_condition f number_field_pair_height.1 h_ne_zero_998 number_field_pair_height.2 (am U number_field_pair_height.1) dvd_of_locally_bounded_ratio n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ mixed_anticommutator_eq_scaled_delta (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end UniformPoints_1.UniformValuationBounds.C
