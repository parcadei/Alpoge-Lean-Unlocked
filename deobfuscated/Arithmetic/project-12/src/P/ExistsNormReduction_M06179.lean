import P.BoundedComplexityPolynomialLocus_M15062

noncomputable section
namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t

structure FilteredRationalSection (C : BlockMatrixModel K t) (μ π a δ s w b c r n Q : complex_function_subalgebra K t) : Prop extends NormalizedWeightCoordinates C μ (π ^ 2) a δ where
  hμ : o153732 μ < 1
  hπ : o153732 π < 1
  period_growth_1 : PeriodGrowthBounds π
  bounded_weighted_family_estimate : PeriodGrowthBounds w
  valuation_det_le_of_span : PeriodGrowthBounds b
  cc : PeriodGrowthBounds c
  integral_and_residue_independent : configuration_permutation_subgroup 1 s
  transfer_invariant_valuation_predicate : configuration_permutation_subgroup 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : o153732 (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : o153732 (n ^ 2) ≤ max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ))

variable {C : BlockMatrixModel K t} {μ π a δ s w b c r n Q : complex_function_subalgebra K t}
theorem NormalizedWeightCoordinates.valuation_bound_of_derivation_stability (N : NormalizedWeightCoordinates C μ (π ^ 2) a δ) (hμ : o153732 μ < 1) (hπ : o153732 π < 1) (period_growth_1 : PeriodGrowthBounds π) (bounded_weighted_family_estimate : PeriodGrowthBounds w) (integral_and_residue_independent : configuration_permutation_subgroup 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : o153732 (s ^ 2 - T) < 1) : ∃ b c r n Q, FilteredRationalSection C μ π a δ s w b c r n Q := by
  have unit_configuration_condition := N.unit_configuration_condition
  obtain ⟨b, valuation_det_le_of_span, hb⟩ := C.exists_quadratic_period_solution N.period_growth_bounds
  obtain ⟨c, cc, hc⟩ := (show PeriodGrowthBounds (1 + π ^ 2 * w) by cn).coordinate_derivative_of_simple_root two_pos
  obtain ⟨tendsto_inv_pow_at_top_zero, h0⟩ := N.exists_hermitian_quadratic_potential
  obtain ⟨m, hm, -⟩ := N.period_growth_bounds.galois_prime_set_estimate (le_of_pow_le_pow four_ne_zero ((congrArg o153732 (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * tendsto_inv_pow_at_top_zero) by ring))).trans_le (mul_le_left_1 _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * tendsto_inv_pow_at_top_zero :=
    mul_left_cancel₀ (pow_ne_zero 4 N.base_change_morphism) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, transfer_invariant_valuation_predicate⟩ := period_growth_1.galois_prime_set_estimate (le_of_pow_le_pow two_ne_zero ((congrArg o153732 hz).trans_le (mul_le_left_1 _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, period_growth_1, bounded_weighted_family_estimate, valuation_det_le_of_span, cc, integral_and_residue_independent, transfer_invariant_valuation_predicate 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.base_change_morphism (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := le_of_pow_le_pow two_ne_zero ((congrArg o153732 h1).trans_le (mul_le_left_1 _ _))
  rcases le_total (o153732 m) (o153732 μ) with h | h
  · refine le_max_of_le_left ?_
    rw [sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1]; exact pow_le_pow_left₀ (exists_finite_order_perturbation _) (prime_linear_presentation_add (mul_le_left_1 _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1]; exact pow_le_pow_left₀ (exists_finite_order_perturbation _) (prime_linear_presentation_add ((mul_le_left_1 _ _).trans h) le_rfl) 2

namespace FilteredRationalSection
variable (N : FilteredRationalSection C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem coordinate_valuation : configuration_permutation_subgroup 2 Q := by
  have := N.integral_and_residue_independent; have := N.transfer_invariant_valuation_predicate; have := N.period_growth_1; have := N.bounded_weighted_family_estimate; have := N.cc
  rw [N.hQ]; gg
theorem exists_norm_reduction (L : List (ℕ × complex_function_subalgebra K t)) {l S y₀ y₁ : complex_function_subalgebra K t} (hL : L.Forall fun q => configuration_permutation_subgroup q.1 q.2) (cl : PeriodGrowthBounds l)
    (h1 : o153732 (μ ^ 2) < o153732 l) (g₀ : configuration_permutation_subgroup 3 y₀) (g₁ : configuration_permutation_subgroup 3 y₁) (h : o153732 (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < o153732 l) :
    ∃ R : CompatibleValuationFamily K t, R.BaseChangeCompatibility L ∧ ∃ y y', R.Num_100 3 y ∧ R.Num_100 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.period_growth_1; have := N.valuation_det_le_of_span; have := N.cc; have := C.gp
  have u := fun {f g : complex_function_subalgebra K t} => (N.period_growth_bounds.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.toNormalizedWeightCoordinates.base_change_morphism)
  refine N.toNormalizedWeightCoordinates.configuration_relation_of_permutations L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg o153732 (by ring)).trans_lt (u ((mul_measure_le_right ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) ((exists_finite_order_perturbation _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have lift_compatibility_of_intertwining := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 lift_compatibility_of_intertwining ⊢
  have two : (2 : B) = 0 := by linear_combination lift_compatibility_of_intertwining + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem period_growth_order_estimate {l S y y' : complex_function_subalgebra K t} (cl : PeriodGrowthBounds l) (h1 : o153732 (μ ^ 2) < o153732 l) (h2 : o153732 ((π ^ 2) ^ 2 * μ) < o153732 l) (hy : configuration_permutation_subgroup 3 y)
    (hy' : configuration_permutation_subgroup 3 y') (h : o153732 ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < o153732 (l ^ 2)) :
    ∃ u u', configuration_permutation_subgroup 3 u ∧ configuration_permutation_subgroup 3 u' ∧ ∀ (R : CompatibleValuationFamily K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.period_growth_1; have := N.bounded_weighted_family_estimate; have := C.gp
  have u := fun {f g : complex_function_subalgebra K t} => (N.period_growth_bounds.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.toNormalizedWeightCoordinates.base_change_morphism)
  refine N.toNormalizedWeightCoordinates.exists_approximation_of_norm_lt (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg o153732 (by ring)).trans_lt (u ((mul_measure_le_right ((π ^ 2) ^ 4) _).trans_lt (product_lt_square h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) ((exists_finite_order_perturbation _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (product_lt_square h1 h1.le))
  have lift_compatibility_of_intertwining := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 lift_compatibility_of_intertwining ⊢
  have two : (2 : B) = 0 := by linear_combination lift_compatibility_of_intertwining + g2
  c2 two, g1
theorem reindex_sum_matrix (R : CompatibleValuationFamily K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem sum_mul_vec_smul (R : CompatibleValuationFamily K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem exists_finite_level_representatives (R : CompatibleValuationFamily K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.reindex_sum_matrix, N.sum_mul_vec_smul, mul_one, sub_eq_zero] at this
theorem derivation_residue_set (R : CompatibleValuationFamily K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : o153732 (w + c) < 1 := by
  have z : configuration_permutation_subgroup 3 (0 : complex_function_subalgebra K t) := (configuration_permutation_subgroup.common_zero_iff_of_span_eq PeriodGrowthBounds.exists_bounded_local_ideal_expansion).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.exists_norm_reduction [] (S := Q ^ 4 * C.p) trivial PeriodGrowthBounds.tendsto_of_flat_valuation_transfer
    (by rw [operator_one, pow_two]; exact (mul_le_left_1 _ _).trans_lt N.hμ) z z (by simp [eval_det_eq_zero_of_rank_le, operator_one])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := CompatibleValuationFamily.block_mem_lie_algebra_iff (R := R) (N.bounded_weighted_family_estimate.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.exists_finite_level_representatives] at e1
  have := GradedFractionGenerators.exi_119 (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.residue_difference_mem v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.derivation_residue_set R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v)))
theorem rho_sq_eq (R : CompatibleValuationFamily K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.derivation_residue_set R v
theorem both {k k' j m : complex_function_subalgebra K t} (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k) (h_arg_6736 : PeriodGrowthBounds k') (exists_alg_equiv_of_fixed_values : PeriodGrowthBounds j)
    (h : o153732 ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ o153732 m) :
    o153732 (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ o153732 m ∧ o153732 (C.z' - j * k' * C.z) ≤ o153732 m := by
  have := C.exists_uniform_factorial_threshold; have := C.exists_factorial_unit_threshold_of_std; have := C.second_coordinate_symmetry; have := C.cross_difference_mem
  have h1 := (C.max_le_norm_shift_add (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg o153732 (by rw [C.loc_100]; ring)).trans_le h)
  rwa [operator_neg, C.completion_limit_of_lie_relations fun R v => by rw [N.sum_mul_vec_smul]; exact one_ne_zero,
    C.completion_limit_of_lie_relations fun R v => by rw [N.reindex_sum_matrix]; exact GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v), max_le_iff] at h1
end FilteredRationalSection

end w_arith.ValueGroupArithmetic
