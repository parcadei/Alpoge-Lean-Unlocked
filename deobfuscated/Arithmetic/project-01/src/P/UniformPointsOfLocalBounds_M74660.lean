import P.WeightedIrreducibilityBounds_M55354

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationExtension_7
open IntermediateField Set
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
theorem adjoin_ratios_eq_top {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem normalized_power_in_adjoin {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem uniform_points_of_local_bounds_2 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (jac : UniformPoints_1.polynomial_boundedness) (valuation_condition_of_uniform_bounds : UniformPoints_1.valuation_tuple_of_minimality_and_basis) (mem_base_of_mem_dvr_localizations : UniformPoints_1.even_theta_relation_condition_2) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) : UniformPoints_1.valuation_extension_condition_9 := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι _ x top ac o cont_diff_at_smul_fderiv_apply
  have t := fun b => adjoin_ratios_eq_top top o (cont_diff_at_smul_fderiv_apply b).1
  have j := fun b => jac k K fg σ z D exists_valuation_comparison_family ι _ (t b) ac (cont_diff_at_smul_fderiv_apply b).2
  refine ⟨fun O b ⟨_, h, u, i, exists_monic_division_degree_bound, hu⟩ => ?_, fun m g h => UniformBounds_1.mem_valuation_submodule_iff.2 fun O bounded_complexity_of_uniform_implication => ?_⟩
  · obtain ⟨J, Δ, prime_condition_of_exponent_one, v, tb⟩ := j b O (dvd_of_frequently_pow_dvd k K fg σ O u i exists_monic_division_degree_bound).1.2 h
    exact ⟨J, valuation_condition_of_uniform_bounds k K fg σ z D exists_valuation_comparison_family ι _ (t b) J Δ O u i prime_condition_of_exponent_one tb h v exists_monic_division_degree_bound hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (normalized_power_in_adjoin O _ (cont_diff_at_smul_fderiv_apply b).1).2 (hb l)
  obtain ⟨J, Δ, prime_condition_of_exponent_one, v, tb⟩ := j b O bounded_complexity_of_uniform_implication.2 mem
  have n := pow_ne_zero m ((exists_homogeneous_of_bounded_polynomial k K fg σ _ tb).2 z D exists_valuation_comparison_family).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (normalized_power_in_adjoin O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, exists_monic_division_degree_bound, hu, m', v', q'⟩ := mem_base_of_mem_dvr_localizations k K fg σ z D exists_valuation_comparison_family ι _ (t b) Δ prime_condition_of_exponent_one.1 _ ⟨O, bounded_complexity_of_uniform_implication.2, mem, v, q⟩
  have := ((uniform_points_of_dehomogenization_1 k K fg σ z D exists_valuation_comparison_family O' _ (dvd_of_frequently_pow_dvd k K fg σ O' u i exists_monic_division_degree_bound).1.2 (valuation_condition_of_uniform_bounds k K fg σ z D exists_valuation_comparison_family ι _ (t b) J Δ O' u i prime_condition_of_exponent_one tb m' v' exists_monic_division_degree_bound hu)).2.1 m g 1).1
    (h O' b ⟨(cont_diff_at_smul_fderiv_apply b).1, m', u, i, exists_monic_division_degree_bound, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((normalized_power_in_adjoin O' g n).2 this)
end UniformPoints_1.ValuationExtension_7
