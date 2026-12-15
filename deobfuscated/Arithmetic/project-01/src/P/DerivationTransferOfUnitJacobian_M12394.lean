import P.SumOverDeterminantFiber_M70795
import P.HasDerivAtAffineLine_M71594

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Complex Topology

def intermediate_extension_condition_3 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AlgebraicPeriodData g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicPeriodData g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def mat_110 (s t : Fin 2) : FiniteRelationWitnesses Unit 2 := (fun _ => s, fun _ => t)

noncomputable def derivation_transfer_of_unit_jacobian (s t : Fin 2) (τ : ℂ) : ℂ := EvenAutomorphicFunctionConditions (diagonal fun _ : Unit => τ) (field_range_le_of_ratios_generate (mat_110 s t))

variable {τ : ℂ}

theorem normalized_point_neg {Ω : Matrix Unit Unit ℂ} (h : Adj_101 Ω) (x : V Unit) :
    exi_109 2 Ω (-x) (mat_110 1 1) = -exi_109 2 Ω x (mat_110 1 1) := by
  have e : x + field_range_le_of_ratios_generate (mat_110 1 1) = -(-x + field_range_le_of_ratios_generate (mat_110 1 1)) + exists_kernel_vector_or_bounded_multiplier (1, 1) := by ext <;> simp [mat_110, field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier] <;> ring
  rw [generic_point_eq_orbit_eval h, generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, e, automorphic_norm_formula h, automorphic_norm_neg, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ← mul_assoc, ← determinant_product_equations_add,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ex_eq_of_sub_even (-1)]
  simp [sym, mat_110, field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier, dotProduct]
  ring

theorem theta_fourth_power_identity (h : 0 < τ.im) : derivation_transfer_of_unit_jacobian 1 1 τ = 0 ∧ derivation_transfer_of_unit_jacobian 0 0 τ ^ 4 = derivation_transfer_of_unit_jacobian 1 0 τ ^ 4 + derivation_transfer_of_unit_jacobian 0 1 τ ^ 4 := by
  have h₁ := siegel_diagonal_mul_i (ν := Unit) h
  have e : derivation_transfer_of_unit_jacobian 1 1 τ = 0 := by
    have := normalized_point_neg h₁ 0
    rw [neg_zero, generic_point_eq_orbit_eval h₁, trdeg_of_independent_coordinate_polynomials, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (ex_pow_succ_ne_zero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := finite_theta_fourier_sum h₁
  have e₁ := hc (mat_110 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * derivation_transfer_of_unit_jacobian 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (field_range_le_of_ratios_generate (mat_110 1 1)) (exists_kernel_vector_or_bounded_multiplier (up (mat_110 s t)))) *
    (ex ((up (mat_110 s t)).1 ⬝ᵥ (up (mat_110 s t)).2 : ℤ) * derivation_transfer_of_unit_jacobian s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using quadratic_exp_invariant_int_shift 1
  have m : ex (-1) = -1 := by simpa using quadratic_exp_invariant_int_shift (-1)
  simp [e, sym, mat_110, field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier, up, dotProduct, ex_zero_2, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem theta_constant_eq_integer_series (s : Fin 2) : derivation_transfer_of_unit_jacobian s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [derivation_transfer_of_unit_jacobian, ← glued_value_none (isSymm_diagonal _), exists_glued_residue_data]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [mat_110, field_range_le_of_ratios_generate, complex_of_rooted_direction_system, dotProduct, mulVec]
  ring

theorem theta_translate_two (s : Fin 2) : derivation_transfer_of_unit_jacobian s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * derivation_transfer_of_unit_jacobian s 0 τ := by
  rw [theta_constant_eq_integer_series, theta_constant_eq_integer_series, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← determinant_product_equations_add]
  exact ex_eq_of_sub_even (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem theta_at_i_ne_zero (s : Fin 2) : derivation_transfer_of_unit_jacobian s 0 I ≠ 0 := by
  have h := summable_weighted_theta_term (siegel_diagonal_mul_i (ν := Unit) (τ := I) (by simp)).2 (field_range_le_of_ratios_generate (mat_110 s 0)) none
  simp only [Option.elim, one_mul, norm_theta_term_2] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [theta_constant_eq_integer_series, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [mat_110, field_range_le_of_ratios_generate, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem analytic_theta_upper_half_plane (s t : Fin 2) : AnalyticOnNhd ℂ (derivation_transfer_of_unit_jacobian s t) {τ | 0 < τ.im} := by
  have := differentiable_siegel_family (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (siegel_diagonal_mul_i h).2) (field_range_le_of_ratios_generate (mat_110 s t)) none
  simp only [glued_value_none (isSymm_diagonal _)] at this
  exact this

theorem eventually_near_jacobian_ratio : (fun τ => derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (derivation_transfer_of_unit_jacobian 1 0 I / derivation_transfer_of_unit_jacobian 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analytic_theta_upper_half_plane
  have n := theta_at_i_ne_zero
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := derivation_transfer_of_unit_jacobian 1 0 I / derivation_transfer_of_unit_jacobian 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [theta_translate_two] at e₁
  obtain ⟨k, hk⟩ := exists_int_of_ex_two_mul_eq_one (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [ex_zero_2, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem dense_algebraic_complex : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem exists_field_of_even_level (h : 0 < τ.im) (alg : IsAlgebraic ℚ (derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ))
    (ne : (derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) ^ 5 ≠ derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := siegel_diagonal_mul_i (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_fourth_power_identity h
  obtain ⟨n₁, n₀⟩ : derivation_transfer_of_unit_jacobian 1 0 τ ≠ 0 ∧ derivation_transfer_of_unit_jacobian 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (derivation_transfer_of_unit_jacobian 0 1 τ / derivation_transfer_of_unit_jacobian 0 0 τ) ^ 4 = 1 - (derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (derivation_transfer_of_unit_jacobian s t τ / derivation_transfer_of_unit_jacobian 0 0 τ) ∧ (derivation_transfer_of_unit_jacobian s t τ = 0 → mat_110 s t = mat_110 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := theta_algebraicity_transfer h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = mat_110 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ normalized_point_neg h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := sum_over_determinant_fiber (ν := Fin g) h
  let y := fun b : FiniteRelationWitnesses (Fin g) M => ∏ i, theta_coefficient M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / derivation_transfer_of_unit_jacobian 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (algebraic_ex_rational (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    siegel_diagonal_mul_i h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, derivation_transfer_of_unit_jacobian 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [theta_coefficient, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem exists_diagonal_algebraic_period_data {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ derivation_transfer_of_unit_jacobian 0 0 τ ≠ 0 ∧
    derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = diagonal fun _ => τ := by
  have reduction_of_canonical_height_hypotheses : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((dense_algebraic_complex.sdiff_finite reduction_of_canonical_height_hypotheses).sdiff_finite hS).inter_nhds_nonempty eventually_near_jacobian_ratio
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => exists_field_of_even_level h alg ne g⟩

theorem number_field_tower_criterion : intermediate_extension_condition_3 := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := exists_diagonal_algebraic_period_data Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := exists_diagonal_algebraic_period_data hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  obtain ⟨c, c₀, hc⟩ := sum_over_determinant_fiber (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (derivation_transfer_of_unit_jacobian s 0 τ * ∏ _ : Fin g, derivation_transfer_of_unit_jacobian 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, theta_coefficient, hc, Fin.prod_univ_succ]
    simp [derivation_transfer_of_unit_jacobian, field_range_le_of_ratios_generate, mat_110, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ infinite_place_bounds_1, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end NumberFieldEmbeddings_1
