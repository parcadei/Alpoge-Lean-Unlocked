import P.ExistsBoundedConjugateFields_M93495

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors.I
open Matrix Complex is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions theta_transformation_law_3 mat_110)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := sum_sq_norm_inner_matrix_mul_vec_eq ν (a⁻¹ • is_algebraic_of_mem_adjoin_1 E θ N P)

theorem exists_column_choice_for_det_product (tr : monomial_parameter_count_condition) (auxiliary_polynomial_substitution_1 : approximate_orbit_set) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → vanishes_on_lifts θ → 0 < H →
    is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, Pad_200 ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * sum_sq_norm_inner_matrix_mul_vec_eq ν ![1, 1 / 2] ^ g * sum_sq_norm_inner_matrix_mul_vec_eq ν (definable_coordinate_bounds (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0)) →
      w = wt ν E θ (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ mixed_monomial_coordinate m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, mixed_monomial_coordinate, mul_comm]
  have s := auxiliary_polynomial_substitution_1 ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ : ∃ φ ψ, EvenHeightInequalities (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * sum_sq_norm_inner_matrix_mul_vec_eq ν ![1, 1 / 2] ^ g) (sum_sq_norm_inner_matrix_mul_vec_eq ν (definable_coordinate_bounds (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀)⁻¹ * PeriodUniformization E (exists_fraction_of_adjoin_eq (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (sum_sq_norm_inner_matrix_mul_vec_eq ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, common_quadratic_bound, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show exists_fraction_of_adjoin_eq (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = exists_fraction_of_adjoin_eq (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [exists_fraction_of_adjoin_eq]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [common_quadratic_bound, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 matrix_submodule_bound_combined
  refine ⟨by simpa [mul_vec_eq_zero_of_det_ne_zero, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [mul_vec_eq_zero_of_det_ne_zero, Nat.cast_smul_eq_nsmul] using (matrix_submodule_bound_combined (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (factorial_exp_bound_le_log_sum fun c => (determinant_product_equations_of_pos _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, mul_vec_eq_zero_of_det_ne_zero] at b
  simpa using a.trans b

theorem theta_intertwiner_ne_zero_of_even (T : EvenAutomorphicFunctionConditions E J θ) (nz : vanishes_on_lifts θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : is_algebraic_of_mem_adjoin_1 E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := uniformization_eq_scalar_mul_lift T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [normalize_nsmul (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show exists_fraction_of_adjoin_eq 2 _ = mat_110 c from
    funext fun i => by simp [exists_fraction_of_adjoin_eq, mat_110]] at this
  exact mul_ne_zero (exists_exponent_sub_ne_zero _) hc this

theorem coordinate_estimate_bound (h1 : intermediate_field_relation_hypothesis) {x : κ → ℂ} (h : NaturalScalarFamilyCondition x) (h0 : 0 ≤ complex_vector_height x) :
    NaturalScalarFamilyCondition (definable_coordinate_bounds x) ∧ complex_vector_height (definable_coordinate_bounds x) ≤ Fintype.card κ * complex_vector_height x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (exists_nonzero_dependent_rescaling h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • definable_coordinate_bounds x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, complexity_and_degree_pow_le]
    refine factorial_exp_bound_le_log_sum fun p => ?_
    by_cases z : x p.2 = 0
    · simp [definable_coordinate_bounds, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, definable_coordinate_bounds, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => valuation_le_factorial_exp_bound ν x l) (valuation_le_factorial_exp_bound ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem half_add_le_of_le (h1 : intermediate_field_relation_hypothesis) {x : κ → ℂ} (h : NaturalScalarFamilyCondition x) : NaturalScalarFamilyCondition ![(1 : ℂ), 1 / 2] ∧ complex_vector_height ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (exists_nonzero_dependent_rescaling h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [complexity_and_degree_pow_le, pow_zero, pow_one, mul_one]
    exact factorial_exp_bound_le_log_sum (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem valuation_cover_of_finite_data (h0 : integral_differential_tensor_lattice) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (frame_residual : y ≠ 0)
    (h : NaturalScalarFamilyCondition fun p : κ × κ' => x p.1 * y p.2) : NaturalScalarFamilyCondition x ∧ NaturalScalarFamilyCondition y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 frame_residual
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨frame_residual, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem number_field_galois_condition_2 : galois_field_condition := by
  rintro h0 h1 tr auxiliary_polynomial_substitution_1 nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := exists_column_choice_for_det_product (ι := ι) tr auxiliary_polynomial_substitution_1
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (exists_nonzero_dependent_rescaling a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := coordinate_estimate_bound h1 a0 p0
  obtain ⟨add_le_mul_add_div, mul_pow_add_sq_le⟩ := half_add_le_of_le h1 a0
  obtain ⟨polynomial_comparison, diff_integral_of_matrix_bounds⟩ := (h1.2.1 _ _ add_le_mul_add_div).2 g
  obtain ⟨differential_comparison, valuation_data_of_base⟩ := h1.2.2 _ _ _ _ polynomial_comparison r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, Pad_200 ν t → sum_sq_norm_inner_matrix_mul_vec_eq ν x ≤ (t ^ 2 ^ Fintype.card ι *
        sum_sq_norm_inner_matrix_mul_vec_eq ν ![1, 1 / 2] ^ g * sum_sq_norm_inner_matrix_mul_vec_eq ν (definable_coordinate_bounds (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0))) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq ν y) → NaturalScalarFamilyCondition y → x ≠ 0 → NaturalScalarFamilyCondition x ∧ complex_vector_height x ≤ complex_vector_height y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨evr_100, blm_100⟩ := (h1.2.1 _ _ differential_comparison).2 k
      obtain ⟨def_100, par_102⟩ := h1.2.2 _ _ _ _ evr_100 hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 def_100 x0).imp_right fun b => b.trans ?_
      · rw [factorial_exp_bound_prod, complexity_and_degree_pow_le, factorial_exp_bound_prod, complexity_and_degree_pow_le, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [par_102, blm_100, valuation_data_of_base, diff_integral_of_matrix_bounds, Nat.cast_mul, add_comm _ (complex_vector_height y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg mul_pow_add_sq_le).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, NaturalScalarFamilyCondition ((is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀)⁻¹ • is_algebraic_of_mem_adjoin_1 E θ N P) → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N P) := fun h =>
    smul_inv_smul₀ s0 (is_algebraic_of_mem_adjoin_1 E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (theta_intertwiner_ne_zero_of_even T nz (N := N) h h2 P)
  have eight_mul_sq_le_add_three_cube := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have mul_le_small_rpow : ∀ P Q, (fun p : _ × _ => ((is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀)⁻¹ • is_algebraic_of_mem_adjoin_1 E θ (4 * H) P) p.1 *
      ((is_algebraic_of_mem_adjoin_1 E θ (4 * H) 0 c₀)⁻¹ • is_algebraic_of_mem_adjoin_1 E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (eight_mul_sq_le_add_three_cube P)).elim fun i hi =>
    (Function.ne_iff.1 (eight_mul_sq_le_add_three_cube Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have valuation_eq_uniformizer_pow_2 : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ (4 * H) P)) (b : NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [factorial_exp_bound_prod, complexity_and_degree_pow_le, factorial_exp_bound_prod]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (mul_le_small_rpow (P + Q) (P - Q))
  have pm := fun P Q a b => (valuation_cover_of_finite_data h0 (eight_mul_sq_le_add_three_cube _) (eight_mul_sq_le_add_three_cube _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨eight_mul_sq_le_add_three_cube _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (root_value_le_of_monic fun c => ?_)).2 a0 (theta_intertwiner_ne_zero_of_even T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [complexity_and_degree_pow_le]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (valuation_eq_uniformizer_pow_2 _ (eight_mul_sq_le_add_three_cube _))).1).2 i j
  · obtain ⟨z, d, map_zeta_ratio_inv_action, k⟩ := uniformization_eq_scalar_mul_lift T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := MatrixSubmoduleGeometry.D.phase_pow_eq_one_2 E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, is_algebraic_of_polynomial_relation] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, map_zeta_ratio_inv_action, mul_one]), ?_⟩
    rw [mul_assoc, ← k, reduce_vector_add, normalize_nat_smul_eq_cast M0, is_algebraic_of_mem_adjoin_1, PeriodUniformization, PeriodUniformization, add_comm (mixed_monomial_coordinate a)]
    simp [exists_integral_adjoint_separator, product_coefficient_zero]
  · rintro _ is_compatible_lie_extension ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right is_compatible_lie_extension M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne is_compatible_lie_extension (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, analytic_complexity_bound⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have valuation_bound_of_zero_free_polydisc := ((h1.2.1 _ _ d1).2 2).2
    have derivation_six_eq_zero := (pr P Q a b).2
    have h_loc_23559 := (key (fun Γ _ ν t p => by
      rw [factorial_exp_bound_prod, complexity_and_degree_pow_le, factorial_exp_bound_prod]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (valuation_eq_uniformizer_pow_2 2 (mul_le_small_rpow P Q))).2
    rw [valuation_bound_of_zero_free_polydisc, d2, analytic_complexity_bound, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at derivation_six_eq_zero h_loc_23559
    exact abs_le.2 ⟨by linarith, by linarith⟩

end is_admissible_matrix.complex_span_of_rational_vectors.I
