import P.ExistsPeriodGrowthBounds_M16281

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem quartic_expansion {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := add_pow_eight_mod_two_mul (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := add_pow_eight_mod_four v (v * t)
  obtain ⟨add_le_mul_add_div, mul_pow_add_sq_le, h3⟩ : ∃ add_le_mul_add_div mul_pow_add_sq_le, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * add_le_mul_add_div + 2 * mul_pow_add_sq_le :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * mul_pow_add_sq_le + f ^ 7 * add_le_mul_add_div, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * mul_pow_add_sq_le) * h⟩

theorem GradedFractionGenerators.tendsto_of_flat_valuation_transfer {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (lie_generators_eq_smul : e * f = 0) (exists_valuation_witnesses : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have spe_100 : f * d = f * c * (1 + t) := G.eq_of_sq_eq_1 (by linear_combination f ^ 2 * exists_valuation_witnesses + f * s * (1 + t) * lie_generators_eq_smul)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := GradedFractionGenerators.exists_quartic_decomposition (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, spe_100]; ring)
  refine ⟨k, hk, k', hk', finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, ?_⟩
  obtain ⟨a, ha, b, hb, eval_zero_combination_eq_sq⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, finite_prime_condition_of_max_valuation_diff⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨evr_100, blm_100, -⟩ := GradedFractionGenerators.algebraic_independent_of_adjoin_eq_top ht hw (add_mem (pow_mem hk 2) hk₀) hw (GradedFractionGenerators.exi_119
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, eval_zero_combination_eq_sq] at e2; c2 two, e2))
  exact ⟨by c2 two, blm_100, by c2 two, evr_100 + m * blm_100⟩
theorem GradedFractionGenerators.valuation_perturbed_product_eq_one {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t
theorem NormalizedWeightCoordinates.tendsto_of_flat_valuation_transfer {C : BlockMatrixModel K t} {μ φ a δ n : complex_function_subalgebra K t} (N : NormalizedWeightCoordinates C μ φ a δ) (hφ : o153732 φ < 1) (ha : ¬ o153732 a < 1) (hn : PeriodGrowthBounds n)
    (hσ : o153732 (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ o153732 μ < 1 ∨ o153732 n = 1 ∧ o153732 (1 + n) = 1) : o153732 μ < 1 ∧ ∃ v c g s, PeriodGrowthBounds v ∧
      PeriodGrowthBounds c ∧ PeriodGrowthBounds g ∧ o153732 v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ o153732 (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have period_growth := N.period_growth
  obtain ⟨v, commuting_span_involution_bound, -, ho⟩ := C.uniformizer_remainder_bound (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact GradedFractionGenerators.period_pair_kernel_criterion (R.residue_difference_mem v)) ga
  obtain ⟨e, f, s, ce, cf, integral_and_residue_independent, complex_linear_part_basis, rfl, hf⟩ : ∃ e f s, PeriodGrowthBounds e ∧ PeriodGrowthBounds f ∧ configuration_permutation_subgroup 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ o153732 f < 1 ∧ ¬ o153732 s < 1) := by
    rcases le_or_gt (o153732 (a - v * (1 + T))) (o153732 φ) with b | b
    · obtain ⟨s, eval_sum_smul_basis, -, integral_and_residue_independent⟩ := N.period_growth_bounds.galois_prime_set_estimate b
      exact ⟨φ, 1, s, N.period_growth_bounds, PeriodGrowthBounds.tendsto_of_flat_valuation_transfer, integral_and_residue_independent 1 (by gg), eval_sum_smul_basis, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := exists_bounded_representative_1 (a - v * (1 + T))
      obtain ⟨s, eval_sum_smul_basis, -, integral_and_residue_independent⟩ := ce.galois_prime_set_estimate he.ge
      obtain ⟨f, lie_generators_eq_smul, cf, -⟩ := ce.galois_prime_set_estimate (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.period_growth_bounds, integral_and_residue_independent 1 (by gg), eval_sum_smul_basis, lie_generators_eq_smul, Or.inr ⟨ce.lt_one_of_mul_lt_1 (((congrArg o153732 lie_generators_eq_smul.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.weight_lt_of_boundary_bound (fiber_operator_ne_zero (((exists_finite_order_perturbation _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg o153732 eval_sum_smul_basis.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.base_change_morphism
  have cont_diff_at_smul_fderiv_apply : ∀ (k : ℕ) (x w : complex_function_subalgebra K t), x = e ^ k * (e * f * w) → o153732 x < o153732 (e ^ k) := fun k x w hx =>
    (congrArg o153732 hx).trans_lt ((ce.pow k).weight_lt_of_boundary_bound (pow_ne_zero k e0) ((mul_le_left_1 _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := commuting_span_involution_bound.coordinate_derivative_of_simple_root two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination complex_linear_part_basis
  obtain ⟨w, hw⟩ := quartic_expansion μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', is_unit_det_of_mem_group, h_arg_1372, e2⟩ := N.exists_approximation_of_norm_lt (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (cont_diff_at_smul_fderiv_apply 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (cont_diff_at_smul_fderiv_apply 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, submodule_estimate_of_analytic_bounds, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.configuration_relation_of_permutations [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨integral_and_residue_independent, is_unit_det_of_mem_group, h_arg_1372⟩ (ce.pow 4) (cont_diff_at_smul_fderiv_apply 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_ball_differentiable_scaled_chart (K := K) (t := t) (norm_pos_of_ne_zero_1 (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (cont_diff_at_smul_fderiv_apply 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.exists_hermitian_quadratic_potential
  have com_109 : PeriodGrowthBounds (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have lie_generators_eq_smul := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have eval_sum_smul_basis : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have f670928 : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [lie_generators_eq_smul v, zero_mul, add_zero, eval_sum_smul_basis v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 using fun v => GradedFractionGenerators.tendsto_of_flat_valuation_transfer (d := R.ρ v δ) (R.residue_difference_mem v) (CompatibleValuationFamily.block_mem_lie_algebra_iff cf v) (CompatibleValuationFamily.block_mem_lie_algebra_iff cc v) (CompatibleValuationFamily.block_mem_lie_algebra_iff hn v)
    (CompatibleValuationFamily.block_mem_lie_algebra_iff com_109 v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (lie_generators_eq_smul v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [lie_generators_eq_smul v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [eval_sum_smul_basis v, f670928 v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, f670928 v] at this
      exact this)
  have key : ∀ j, PeriodGrowthBounds j → (∀ v, k v = R.ρ v j) → ∃ g, PeriodGrowthBounds g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j exists_alg_equiv_of_fixed_values hj => by
    have hs' : R.Num_100 1 fun v => R.ρ v s := hs
    have h_loc_4924 : R.Num_100 1 fun v => R.T v := submodule_estimate_of_analytic_bounds
    have o' : R.Num_100 0 fun _ => 1 := (CompatibleValuationFamily.Num_100.common_zero_iff_of_span_eq PeriodGrowthBounds.tendsto_of_flat_valuation_transfer).congr fun v => (map_one _).symm
    have hy1 : R.Num_100 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := CompatibleValuationFamily.exists_period_growth_bound (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o submodule_estimate_of_analytic_bounds hk' 0 0 (by g_of_lefschetz_and_symmetric_operators o)
      (fun v d b => GradedFractionGenerators.valuation_perturbed_product_eq_one (add_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff hn v) (pow_mem (CompatibleValuationFamily.block_mem_lie_algebra_iff hn v) 2)) d b)
      (CompatibleValuationFamily.Num_100.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by g_of_lefschetz_and_symmetric_operators o)
        fun v => by rw [← hj v]; c2 (R.G v).two, integral_polynomial_hypothesis_of_aux_conditions v)
      (CompatibleValuationFamily.Num_100.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by g_of_lefschetz_and_symmetric_operators o)
        fun v => by rw [← hj v]; c2 (R.G v).two, finite_prime_condition_of_max_valuation_diff v)
    obtain ⟨g', cg', rfl⟩ := cg.coordinate_derivative_of_simple_root four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have not_countable_image_ball : o153732 (c ^ 2) = 1 := le_antisymm (exists_compatible_coordinate_lift _) (le_of_not_gt fun b =>
      ha (size_add_lt_of_lt ((mul_le_left_1 _ _).trans_lt b) ((mul_le_left_1 _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have prime_bound_of_valuation_reduction : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).eq_of_sq_eq_1 (by
        rw [← eval_zero_combination_eq_sq v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) prime_bound_of_valuation_reduction
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), commuting_span_involution_bound, cc, cg, not_countable_image_ball, by ring, (R.ker _).2 fun v => ?_⟩
      have := finite_prime_condition_of_max_valuation_diff v
      rw [hg v, prime_bound_of_valuation_reduction v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq_1 (by c2 (R.G v).two, this))
    · exfalso
      have evr_100 := R.nz hn h1 R.root
      have blm_100 := R.nz (PeriodGrowthBounds.tendsto_of_flat_valuation_transfer.add hn) h2 R.root
      have def_100 := R.nz commuting_span_involution_bound not_countable_image_ball R.root
      have par_102 := eval_sum_smul_basis R.root
      rw [lie_generators_eq_smul, zero_mul, add_zero, ← mul_assoc] at par_102
      have auxiliary_height_bound := mul_right_cancel₀ (GradedFractionGenerators.period_pair_kernel_criterion (R.residue_difference_mem R.root)) par_102
      have polynomial_matrix_data_1 := h_loc_14860 R.root
      rw [← eval_zero_combination_eq_sq] at polynomial_matrix_data_1
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at blm_100 def_100 polynomial_matrix_data_1
      refine mul_ne_zero (pow_ne_zero 4 def_100) (mul_ne_zero (pow_ne_zero 7 blm_100) (pow_ne_zero 3 evr_100)) ?_
      rw [← mul_pow (R.ρ R.root μ), auxiliary_height_bound] at polynomial_matrix_data_1
      c2 (R.G R.root).two, polynomial_matrix_data_1
  · have prime_bound_of_valuation_reduction : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).eq_of_sq_eq_1 (by
      rw [← eval_zero_combination_eq_sq v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ PeriodGrowthBounds.exists_bounded_local_ideal_expansion prime_bound_of_valuation_reduction
    refine (hs1 (ho e s g ce e0 complex_linear_part_basis cg ((R.ker _).2 fun v => ?_))).elim
    have := finite_prime_condition_of_max_valuation_diff v
    rw [hg v, prime_bound_of_valuation_reduction v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq_1 ((R.G v).eq_of_sq_eq_1 (by linear_combination this)))

end w_arith.ValueGroupArithmetic
