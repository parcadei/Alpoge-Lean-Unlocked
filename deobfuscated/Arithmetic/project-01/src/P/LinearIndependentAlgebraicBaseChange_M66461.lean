import P.DerivationEmbeddingInvariance_M42459
import P.NormSqMulPowLeSumOfSquares_M13492
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open MvPolynomial ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple is_dependent_over_set PlaneCurveParametrizationData AnalyticDifferential_4
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem AnalyticDifferential_4.linear_independent_algebraic_base_change (s : Adj_101 W) (c : FiniteRelationWitnesses (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * exi_110 4 W v b = 0) (b : FiniteRelationWitnesses (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [exi_110, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : FiniteRelationWitnesses (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (field_range_le_of_ratios_generate b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, lattice_embedding_zero, this, mul_zero, Complex.ofReal_zero, ex_zero_2]
      map_mul' := fun l l' => by rw [toAdd_mul, weierstrass_p_add, sym_add_right_1, mul_add, Complex.ofReal_add, determinant_product_equations_add] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l) - sym (field_range_le_of_ratios_generate b') (exists_kernel_vector_or_bounded_multiplier l) = m := fun l => exists_int_of_ex_two_mul_eq_one (mul_right_cancel₀ (ex_pow_succ_ne_zero ((2 * sym (field_range_le_of_ratios_generate b') (exists_kernel_vector_or_bounded_multiplier l) : ℝ) : ℂ)) (by
      rw [one_mul, ← determinant_product_equations_add, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [embedding_single_eq] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [lattice_embedding_basis] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (dense_translated_nonvanishing s (field_range_le_of_ratios_generate b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions W) w) (funext fun l => by
    have q := z' (w + exists_kernel_vector_or_bounded_multiplier l.toAdd)
    simp only [automorphic_lattice_translate s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (ex_pow_succ_ne_zero (-(sym (exists_kernel_vector_or_bounded_multiplier l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions W) w * ex ((2 * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (ex_pow_succ_ne_zero _) (add_comm (field_range_le_of_ratios_generate b) w ▸ hw))

theorem canonical_height_differential (exists_shift_norm_prod_ge : CanonicalHeights_1.absolute_value_condition_56) : CanonicalHeights_1.generated_degree_bound_of_derivation := by
  intro h e W c₀ ε θ dyadic_quadratic_valuation_bound T _ x τ ρ homogeneous_system_of_integral_extension
  have s := dyadic_quadratic_valuation_bound.sg
  obtain ⟨π, hπ⟩ := s.exists_continuous_linear_equiv_uniformization
  have exists_injective_matrix_extension : ∀ z, ∃ v, eve_101 W v = z := fun z => hπ ▸ π.surjective z
  have torsion_x_mem_valuation_subring : AnalyticOnNhd ℂ (weierstrass_root_parameters 4 W) Set.univ :=
    differentiable_period_family (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have level_coordinate_comparison : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ exi_110 4 W v = t • (e ∘ x a) := fun a v q => (homogeneous_system_of_integral_extension.val a v q).imp fun t k =>
    ⟨fun z => s.reduction_ne_zero_of_even (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • exi_110 4 W v := fun a q => by
    obtain ⟨v, wed_100⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := level_coordinate_comparison a v wed_100.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have bounded_complexity_of_uniform_implication : DenseRange (chain_of_injective_reindexing : auxiliary_index_type (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have exists_computable_phase_bound : ∀ P, padic_matrix_polynomial_condition x P ↔ ∀ (t : ℂ) z, eval₂ e (t • weierstrass_root_parameters 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := exists_injective_matrix_extension z
    have matrix_reduction_of_auxiliary_bounds : Continuous fun v => eval₂ e (t • weierstrass_root_parameters 4 W (eve_101 W v)) P :=
      (ana_103 e (Y := fun z => t • weierstrass_root_parameters 4 W z) (fun p _ => (torsion_x_mem_valuation_subring p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (eve_101 W))
    refine bounded_complexity_of_uniform_implication.induction_on v (isClosed_eq matrix_reduction_of_auxiliary_bounds continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := level_coordinate_comparison _ _ (homogeneous_system_of_integral_extension.tor a)
    rw [s.four_tuple_congr] at k
    rw [(eq_inv_smul_iff₀ (ex_pow_succ_ne_zero _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.four_tuple_congr, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (minimal_relation_of_independent_eval e torsion_x_mem_valuation_subring P P' ((exists_computable_phase_bound _).1 q)).imp (exists_computable_phase_bound _).2 (exists_computable_phase_bound _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := AnalyticDifferential_4.tendsto_of_flat_valuation_transfer p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (linear_independent_algebraic_base_change s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (exists_computable_phase_bound _).1 q (ex ((4 : ℕ) ^ 2 * (complex_of_rooted_direction_system v.1 ⬝ᵥ eve_101 W v))) (eve_101 W v)
    rw [← s.four_tuple_congr, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := addition_formula_derivatives e (exists_shift_norm_prod_ge h) torsion_x_mem_valuation_subring P P' n c (fun a => nz ((exists_computable_phase_bound _).2 a)) hc ((exists_computable_phase_bound _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (complex_of_rooted_direction_system v.1 ⬝ᵥ eve_101 W v)) * r (eve_101 W v) := ⟨_, rfl⟩
  have maximal_valuation_difference : ∀ (t : ℂ) v, eval₂ e (t • exi_110 4 W v) P = R v * (t * eval₂ e (t • exi_110 4 W v) P') := fun t v => by
    rw [s.four_tuple_congr, smul_smul, r2, hR]; ring
  have admissible_parameter_pair : Continuous R := DifferentiablePointGerm.continuous_of_power_perturbation_bound (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have has_prescribed_valuation_weights_1 : ∀ l v, R (v + exists_kernel_vector_or_bounded_multiplier l) = ex ((4 : ℕ) ^ 2 * sym v (exists_kernel_vector_or_bounded_multiplier l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (exists_kernel_vector_or_bounded_multiplier l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + exists_kernel_vector_or_bounded_multiplier l) by fun_prop) (c1.mul admissible_parameter_pair) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • weierstrass_root_parameters 4 W (eve_101 W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (ex_pow_succ_ne_zero _)).2 (s.four_tuple_congr 4 v).symm, smul_smul] at m
    have com_109 := ex_pow_succ_ne_zero ((4 : ℕ) ^ 2 * sym v (exists_kernel_vector_or_bounded_multiplier l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (ex_pow_succ_ne_zero ((4 : ℕ) ^ 2 * (complex_of_rooted_direction_system v.1 ⬝ᵥ eve_101 W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (complex_of_rooted_direction_system v.1 ⬝ᵥ eve_101 W v)))⁻¹ = u at t0 m'
    have a := maximal_valuation_difference (u * (ex ((4 : ℕ) ^ 2 * sym v (exists_kernel_vector_or_bounded_multiplier l)))⁻¹) (v + exists_kernel_vector_or_bounded_multiplier l)
    rw [s.even_theta_lattice_translate (by decide), mul_smul, inv_smul_smul₀ com_109, maximal_valuation_difference, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + exists_kernel_vector_or_bounded_multiplier l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ com_109]
  have definable_exists_finite_coefficient_data : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.is_unit_of_specialized_block_matrix (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : eve_101 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • eve_101 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : complex_of_rooted_direction_system (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • complex_of_rooted_direction_system a.1 := funext fun i => by simp [complex_of_rooted_direction_system]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ definable_exists_finite_coefficient_data, has_prescribed_valuation_weights_1, ← mul_assoc, ← determinant_product_equations_add, sym_smul_left, sym_smul_left, sym_skew a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, ex_zero_2, one_mul]) _ _ ?_
      push_cast
      ring
  have has_prime_valuation_power_bound : ∀ v, R v = ∑ b, γ b * exi_110 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ definable_exists_finite_coefficient_data, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := exists_matrix_descent e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, maximal_valuation_difference, ← k, ← ev, has_prime_valuation_power_bound, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * exi_110 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end CanonicalHeights_1.P
