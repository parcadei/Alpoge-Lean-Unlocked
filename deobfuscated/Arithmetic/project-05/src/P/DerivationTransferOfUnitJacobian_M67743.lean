import P.EvalSmulOfHomogeneousTernary_M79863

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

theorem algebraic_of_fourth_power_relations {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a,
      c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans
      (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem finite_theta_fourier_sum (h : is_period_matrix Ω) : ∃ c : paired_residue_indices ν 2 → ℂ,
    (∀ x, Fintype.card (paired_residue_indices ν 2) * theta_value_1 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b,
      c b * exi_109 2 Ω x b) ∧
      ∀ b, c b * theta_value_1 Ω (residue_period_coordinates b) = ∑ d : paired_residue_indices ν 2,
        complex_phase (-2 * real_pairing (residue_period_coordinates b) (period_lattice_vector (integer_series_to_laurent d))) *
          (complex_phase ((integer_series_to_laurent d).1 ⬝ᵥ (integer_series_to_laurent d).2 : ℤ) * theta_value_1 Ω
          (residue_period_coordinates d) ^ 4) := by
  have integral_of_derivation_valuation_bounds : period_transformation_law Ω 1 fun x => theta_value_1 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using theta_fourfold_product h (a := 0)
      (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using period_function_eq_smul_theta (m := 2) h even_two integral_of_derivation_valuation_bounds fun l => funext fun x => by
    rw [stable_of_integral_pairing, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      one_smul, theta_period_translation_2 h, ← complex_phase_eq_neg_one_pow,
      ← complex_phase_add, mul_pow, ← mul_assoc, ← zpow_natCast (complex_phase _), ← phase_int_mul, ← complex_phase_add,
      complex_phase_eq_of_even_shift_1 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), complex_phase_zero, one_mul]
    rw [real_pairing_smul_left_1, real_pairing_smul_right_2]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sum_residue_action (m := 2) (F := fun x => theta_value_1 Ω ((1 / 2 : ℝ) • x) ^ 4))
      x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ =>
        period_coordinate_eval_eq h x b ▸ congrFun (hc b) x))
  · simpa [residue_action_on_period_function, period_translate, stable_of_integral_pairing, real_pairing_zero_right, complex_phase_zero,
      residue_vector_eq_inv_smul_period] using (congrFun (hc b) 0).symm

theorem theta_algebraicity_transfer (h : is_period_matrix Ω) {κ : ℂ} (infinite_place_bounds_1 : κ ≠ 0) (alg : ∀ d : paired_residue_indices ν 2,
    IsAlgebraic ℚ (theta_value_1 Ω (residue_period_coordinates d) / κ))
    (odd : ∀ b : paired_residue_indices ν 2, theta_value_1 Ω (residue_period_coordinates b) = 0 → ∀ x,
      exi_109 2 Ω (-x) b = -exi_109 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : paired_residue_indices ν M) : IsAlgebraic ℚ (theta_coefficient M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := finite_theta_fourier_sum h
  have card : (Fintype.card (paired_residue_indices ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * theta_value_1 Ω (residue_period_coordinates b) / κ ^ 4 /
    (theta_value_1 Ω (residue_period_coordinates b) / κ) / ((2 * Fintype.card (paired_residue_indices ν 2) : ℕ) : ℂ)
  have mul_inv_mul_cancel_1 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * complex_phase (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by
        simpa using is_algebraic_phase_int_pairing (residue_coordinates_admissible b)
          (period_lattice_vector_condition (integer_series_to_laurent d)) (-2))
        (IsAlgebraic.mul (by
          simpa using complex_phase_is_algebraic ((integer_series_to_laurent d).1 ⬝ᵥ (integer_series_to_laurent d).2 : ℤ))
            ((alg d).pow 4))
    · rw [← phase_int_mul]
      simpa using complex_phase_is_algebraic (n * (1 / M ^ (2 : ℕ)))
  refine algebraic_of_fourth_power_relations (α := paired_residue_indices ν 2 ⊕ paired_residue_indices ν 2) (y := fun r =>
    theta_coefficient M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using normalized_generic_point_eq_exp h M₀ hM ((2 : ℤ) • integer_series_to_laurent r)
  choose n₂ r₂ h₂ using normalized_generic_point_eq_exp h M₀ hM ((-2 : ℤ) • integer_series_to_laurent r)
  rw [torsion_card_le_degree_pow, period_lattice_vector_zsmul, smul_comm, ← residue_vector_eq_inv_smul_period] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • residue_period_coordinates r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • residue_period_coordinates r))
  rw [smul_neg, theta_value_neg] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * complex_phase (1 / M ^ 2) ^ n₁ b) fun b =>
    c' b * complex_phase (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => mul_inv_mul_cancel_1 b _) fun b => mul_inv_mul_cancel_1 b _, ?_⟩
  have e : (theta_coefficient M Ω r / κ) ^ 4 = (Fintype.card (paired_residue_indices ν 2) * theta_value_1 Ω
    (residue_period_coordinates r) ^ 4 + Fintype.card (paired_residue_indices ν 2) * theta_value_1 Ω
    (residue_period_coordinates r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (paired_residue_indices ν 2))) := by
    rw [theta_coefficient]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : theta_value_1 Ω (residue_period_coordinates b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem siegel_diagonal_mul_i [Finite ν] {τ : ℂ} (h : 0 < τ.im) :
    is_period_matrix (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem sum_over_determinant_fiber {τ : ℂ} (h : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a : period_coordinate_space ν, theta_value_1 (diagonal fun _ => τ) a =
    c * ∏ i, theta_value_1 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := siegel_diagonal_mul_i (ν := Unit) h
  have h₂ := siegel_diagonal_mul_i (ν := ν) h
  let T : ν → period_coordinate_space ν →ₗ[ℝ] period_coordinate_space Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, real_pairing (T i a) (T i b) = real_pairing a b :=
    fun a b => by simp [T, real_pairing, dotProduct]
  obtain ⟨c, hc⟩ :=
    h₂.exists_smul_theta_of_periods (period_transformation_law.witt_filtration_finset_prod h₂ (k := 1) (fun _ => h₁) (fun _ =>
    h₁.period_matrix_level_one) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by
      ext; simp [T, period_vector, complexify_vector_1, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (period_lattice_vector l) = period_lattice_vector (fun _ => l.1 i, fun _ => l.2 i) :=
        fun i => rfl
      simp only [stable_of_integral_pairing, map_add, e, theta_period_translation_2 h₁, ← complex_phase_eq_neg_one_pow,
        ← complex_phase_add, Finset.prod_mul_distrib, ← complex_phase_sum_2,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (period_lattice_vector l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.theta_value_ne_zero
  have c₀ : c ≠ 0 :=
    left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex Topology

def intermediate_extension_condition_3 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AlgebraicPeriodData g M L)) ∧
    (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicPeriodData g M L), ∃ b b',
      u = z.i (z.y b / z.y b')})

def mat_110 (s t : Fin 2) : paired_residue_indices Unit 2 := (fun _ => s, fun _ => t)

noncomputable def derivation_transfer_of_unit_jacobian (s t : Fin 2) (τ : ℂ) : ℂ :=
  theta_value_1 (diagonal fun _ : Unit => τ) (residue_period_coordinates (mat_110 s t))

variable {τ : ℂ}

theorem normalized_point_neg {Ω : Matrix Unit Unit ℂ} (h : is_period_matrix Ω) (x : period_coordinate_space Unit) :
    exi_109 2 Ω (-x) (mat_110 1 1) = -exi_109 2 Ω x (mat_110 1 1) := by
  have e : x + residue_period_coordinates (mat_110 1 1) = -(-x + residue_period_coordinates (mat_110 1 1)) + period_lattice_vector
    (1, 1) := by ext <;> simp [mat_110, residue_period_coordinates, period_lattice_vector] <;> ring
  rw [period_coordinate_eval_eq h, period_coordinate_eval_eq h, stable_of_integral_pairing, stable_of_integral_pairing, e,
    theta_period_translation_2 h, theta_value_neg, ← complex_phase_eq_neg_one_pow, ← complex_phase_add, ← mul_assoc,
    ← complex_phase_add,
    ← neg_mul, ← neg_one_mul (complex_phase _), ← zpow_one (-1 : ℂ), ← complex_phase_eq_neg_one_pow,
      ← complex_phase_add, complex_phase_eq_of_even_shift_1 (-1)]
  simp [real_pairing, mat_110, residue_period_coordinates, period_lattice_vector, dotProduct]
  ring

theorem theta_fourth_power_identity (h : 0 < τ.im) :
    derivation_transfer_of_unit_jacobian 1 1 τ = 0 ∧ derivation_transfer_of_unit_jacobian 0 0 τ ^ 4 = derivation_transfer_of_unit_jacobian 1 0 τ ^ 4 + derivation_transfer_of_unit_jacobian 0 1 τ ^ 4 := by
  have h₁ := siegel_diagonal_mul_i (ν := Unit) h
  have e : derivation_transfer_of_unit_jacobian 1 1 τ = 0 := by
    have := normalized_point_neg h₁ 0
    rw [neg_zero, period_coordinate_eval_eq h₁, stable_of_integral_pairing, zero_add, CharZero.eq_neg_self_iff,
      mul_eq_zero_iff_left (complex_phase_ne_zero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := finite_theta_fourier_sum h₁
  have e₁ := hc (mat_110 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * derivation_transfer_of_unit_jacobian 1 1 τ = ∑ s, ∑ t,
    complex_phase (-2 * real_pairing (residue_period_coordinates (mat_110 1 1))
    (period_lattice_vector (integer_series_to_laurent (mat_110 s t)))) *
    (complex_phase ((integer_series_to_laurent (mat_110 s t)).1 ⬝ᵥ (integer_series_to_laurent (mat_110 s t)).2 : ℤ) * derivation_transfer_of_unit_jacobian s t
      τ ^ 4) at e₁
  have p : complex_phase 1 = -1 := by simpa using complex_phase_eq_neg_one_pow 1
  have m : complex_phase (-1) = -1 := by simpa using complex_phase_eq_neg_one_pow (-1)
  simp [e, real_pairing, mat_110, residue_period_coordinates, period_lattice_vector, integer_series_to_laurent, dotProduct,
    complex_phase_zero, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

private theorem theta_constant_eq_integer_series (s : Fin 2) : derivation_transfer_of_unit_jacobian s 0 τ = ∑' l :
    Unit → ℤ, complex_phase ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [derivation_transfer_of_unit_jacobian, ← period_coordinate_none_1 (isSymm_diagonal _), period_coordinate_2]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [mat_110, residue_period_coordinates, complexify_vector_1, dotProduct, mulVec]
  ring

private theorem theta_translate_two (s : Fin 2) :
    derivation_transfer_of_unit_jacobian s 0 (τ + 2) = complex_phase ((s : ℕ) ^ 2 / 2) * derivation_transfer_of_unit_jacobian s 0 τ := by
  rw [theta_constant_eq_integer_series, theta_constant_eq_integer_series, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← complex_phase_add]
  exact complex_phase_eq_of_even_shift_1 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

private theorem theta_at_i_ne_zero (s : Fin 2) : derivation_transfer_of_unit_jacobian s 0 I ≠ 0 := by
  have h := summable_norm_weighted_theta_term (siegel_diagonal_mul_i (ν := Unit) (τ := I) (by
    simp)).2 (residue_period_coordinates (mat_110 s 0)) none
  simp only [Option.elim, one_mul, norm_theta_term_2] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [theta_constant_eq_integer_series, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [complex_phase, ofReal_exp]
  congr 1
  simp [mat_110, residue_period_coordinates, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

private theorem analytic_theta_upper_half_plane (s t : Fin 2) :
    AnalyticOnNhd ℂ (derivation_transfer_of_unit_jacobian s t) {τ | 0 < τ.im} := by
  have := theta_variation_of_positive_imaginary_part (W := fun τ : ℂ => diagonal fun _ : Unit =>
    τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h =>
      (siegel_diagonal_mul_i h).2) (residue_period_coordinates (mat_110 s t)) none
  simp only [period_coordinate_none_1 (isSymm_diagonal _)] at this
  exact this

theorem eventually_near_jacobian_ratio :
    (fun τ => derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (derivation_transfer_of_unit_jacobian 1 0 I / derivation_transfer_of_unit_jacobian 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analytic_theta_upper_half_plane
  have n := theta_at_i_ne_zero
  refine ((a 1 0 I m).fun_div (a 0 0 I m)
    (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := derivation_transfer_of_unit_jacobian 1 0 I / derivation_transfer_of_unit_jacobian 0 0 I)).mul (a 0 0))
      (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [theta_translate_two] at e₁
  obtain ⟨k, hk⟩ := integer_of_phase_two_mul_eq_one (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [complex_phase_zero, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem dense_algebraic_complex : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
      equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add
    ((isAlgebraic_ratCast ℚ b).mul i)

theorem exists_field_of_even_level (h : 0 < τ.im) (alg : IsAlgebraic ℚ (derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ))
    (ne : (derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) ^ 5 ≠ derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) (g : ℕ) {M : ℕ}
      (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = diagonal fun _ =>
      τ := by
  have h₁ := siegel_diagonal_mul_i (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_fourth_power_identity h
  obtain ⟨n₁, n₀⟩ : derivation_transfer_of_unit_jacobian 1 0 τ ≠ 0 ∧ derivation_transfer_of_unit_jacobian 0 0 τ ≠ 0 :=
    div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (derivation_transfer_of_unit_jacobian 0 1 τ / derivation_transfer_of_unit_jacobian 0 0 τ) ^ 4 = 1 - (derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (derivation_transfer_of_unit_jacobian s t τ / derivation_transfer_of_unit_jacobian 0 0 τ) ∧
    (derivation_transfer_of_unit_jacobian s t τ = 0 → mat_110 s t = mat_110 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := theta_algebraicity_transfer h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = mat_110 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ normalized_point_neg h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := sum_over_determinant_fiber (ν := Fin g) h
  let y := fun b : paired_residue_indices (Fin g) M => ∏ i, theta_coefficient M (diagonal fun _ => τ) (fun _ : Unit =>
    b.1 i, fun _ => b.2 i) / derivation_transfer_of_unit_jacobian 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (complex_phase (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (complex_phase_is_algebraic (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b =>
    ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    siegel_diagonal_mul_i h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, derivation_transfer_of_unit_jacobian 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀),
      funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [theta_coefficient, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem exists_diagonal_algebraic_period_data {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ derivation_transfer_of_unit_jacobian 0 0 τ ≠ 0 ∧
    derivation_transfer_of_unit_jacobian 1 0 τ / derivation_transfer_of_unit_jacobian 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = diagonal fun _ =>
        τ := by
  have reduction_of_canonical_height_hypotheses : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by
      simpa [sub_eq_zero]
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
    simp [derivation_transfer_of_unit_jacobian, residue_period_coordinates, mat_110, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ infinite_place_bounds_1, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end NumberFieldEmbeddings_1

end
