import P.ExistsResidueDerivationBounds_M12331

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArithmeticPolynomial_2
open NumberFieldPolynomials_1 NumberFieldPolynomials_1.RationalBoxApproximation NumberFieldPolynomials_1.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def local_log_height (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem one_le_max_abs_mul_max_inv (de : ℕ) : (1 : ℝ) ≤ local_log_height de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem witt_level_representation_bound {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (v : Fin 2 → K)
    (wed_100 : v ≠ 0) : |logHeight (f.arithmeticAction_1 v) - de * logHeight v| ≤ local_log_height de * hom_100 f := by
  have h4 := C.exists_small_kernel_vector
  have h0 := integer_exponents_for_box_approximation
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (local_log_height (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [local_log_height]; push_cast; ring]
  have hL := eventually_plane_integral_estimate h4 h0 n f v wed_100
  have hU := compare_local_measure_profiles h0 n f v wed_100
  have h_loc_16021 : 0 ≤ binary_pair_height (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_le_of_size_bound : RationalBoxApproximation.hom_100 f = finrank ℚ K + binary_pair_height (n + 1) ![f.F, f.G] := rfl
  have level_ne_one : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have exc_100 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by positivity
  rw [log_height_le_of_size_bound, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg has_matrix_derivative_at_ratio form_nonneg_of_mem, mul_nonneg h_loc_16021 form_nonneg_of_mem, mul_nonneg has_matrix_derivative_at_ratio (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem),
      mul_nonneg h_loc_16021 (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem), mul_le_mul_of_nonneg_left level_ne_one has_matrix_derivative_at_ratio]
  · nlinarith [mul_nonneg has_matrix_derivative_at_ratio form_nonneg_of_mem, mul_nonneg h_loc_16021 form_nonneg_of_mem, mul_nonneg has_matrix_derivative_at_ratio (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem),
      mul_nonneg h_loc_16021 (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem), mul_le_mul_of_nonneg_left exc_100 has_matrix_derivative_at_ratio]

def EquivariantRadialContraction (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (wed_100 f v)) ∧
    0 ≤ wed_100 f v ∧ |wed_100 f v - logHeight v| ≤ C * hom_100 f ∧ wed_100 f (f.arithmeticAction_1 v) = de * wed_100 f v ∧
    (∀ c : K, c ≠ 0 → wed_100 f (c • v) = wed_100 f v) ∧ wed_100 f (derivation_embedding_entry_1 (adapted_coordinate_lift v)) = wed_100 f v

theorem exists_bihomogeneous_coordinates {de : ℕ} (hde : 2 ≤ de) : EquivariantRadialContraction de (local_log_height de) := by
  have m0 := integer_exponents_for_box_approximation
  have dot_product_singleton_words := witt_level_representation_bound (de := de) (by omega)
  rw [← max_eq_left (one_le_max_abs_mul_max_inv de)]
  generalize (local_log_height de : ℝ) = C at dot_product_singleton_words
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have padic_field_derivation : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, cont_diff_at_smul_fderiv_apply⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.arithmeticAction_1^[n] v ≠ 0 := fun v wed_100 n => by
    induction n with
    | zero => exact wed_100
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ hom_100 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have constantZero_1 : 0 ≤ max C 1 * hom_100 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.arithmeticAction_1^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * hom_100 f / 2 / 2 ^ n := fun v wed_100 n => by
    have h := (dot_product_singleton_words K f _ (it v wed_100 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.arithmeticAction_1 (f.arithmeticAction_1^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n = (logHeight (f.arithmeticAction_1 (f.arithmeticAction_1^[n] v)) - de * logHeight (f.arithmeticAction_1^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos padic_field_derivation _), div_div, ← pow_succ']
    exact div_le_div₀ constantZero_1 h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (wed_100 f v)) :=
    fun v wed_100 => (cauchySeq_of_le_geometric_two (step v wed_100)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → wed_100 f (c • v) = wed_100 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.arithmeticAction_1^[n] (c • v) = c' • f.arithmeticAction_1^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, cont_diff_at_smul_fderiv_apply]⟩
    unfold wed_100
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := WittCoordinateLift.exists_nonzero_smul_of_common_image h0
    rw [e, scale v c hc]

theorem exists_uniform_prime_thresholds {de : ℕ} (hde : 2 ≤ de) : finite_ball_condition de (4 * local_log_height de) := by
  have t := graded_word_laws
  have m0 := t.m0
  have core_condition_22 := t.core_condition_22
  have linear_independence_eq := t.linear_independence_eq m0
  have polynomial_property_1 := t.polynomial_property_1
  have number_field_polynomial_eq_1 := t.number_field_polynomial_eq_1 m0 t.m1 (t.ad_cube_apply_eq_ad_apply m0 (t.dot_product_singleton_words local_correction_hypotheses.integer_ring_criterion_of_saturation m0))
  have h3 := exists_bihomogeneous_coordinates hde
  have matrix_geometry_identity := one_le_max_abs_mul_max_inv de
  generalize (local_log_height de : ℝ) = vanishing_of_many_curve_points_2 at h3 matrix_geometry_identity
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ RationalBoxApproximation.wed_100 f v ∧ |RationalBoxApproximation.wed_100 f v - logHeight v| ≤ vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 f ∧ RationalBoxApproximation.wed_100 f (f.arithmeticAction_1 v) = de * RationalBoxApproximation.wed_100 f v :=
    fun K _ _ f v wed_100 => ⟨(h3 K f v wed_100).2.1, (h3 K f v wed_100).2.2.1, (h3 K f v wed_100).2.2.2.1⟩
  have eva_108 : ∀ (K : Type) [Field K] (f : HomogeneousBinaryMap K de) (v : Fin 2 → K), v ≠ 0 → f.arithmeticAction_1 v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have h_loc_11127 : ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de), 0 ≤ RationalBoxApproximation.hom_100 f := by
    intro K _ _ f
    unfold RationalBoxApproximation.hom_100 binary_pair_height
    have := logHeight_nonneg (indexed_coefficients de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have h_loc_1026 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => arithmetic_action_nonvanishing core_condition_22 linear_independence_eq hde f vanishing_of_many_curve_points_2 _ (eva_108 K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := polynomial_property_1 K L s de f
  obtain ⟨log_height_le_of_size_bound, -, hvs⟩ := number_field_polynomial_eq_1 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := core_condition_22 L de J g
  obtain ⟨h_loc_13041, h_loc_7783, hcop, htop, -, -, h_loc_17714, -, -⟩ := m0 L (de ^ J) g'
  have h_le_6417 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 g) = 4 * vanishing_of_many_curve_points_2 * (finrank ℚ K * RationalBoxApproximation.hom_100 g) := by ring
        _ = 4 * vanishing_of_many_curve_points_2 * (finrank ℚ L * RationalBoxApproximation.hom_100 f) := by rw [log_height_le_of_size_bound]
        _ = finrank ℚ L * (4 * vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU h_le_6417.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h h_loc_1026
  have number_field_polynomial_4 : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := denominator_and_pencil_ne_zero (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F) (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G) (de ^ J) number_field_polynomial_4 hcop htop
  have h_loc_25156 := fac L g
  have h_loc_11490 := arithmetic_action_derivative_compatibility g (eva_108 L g) (fun v wed_100 => (h_loc_25156 v wed_100).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.thr_100
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.thr_100
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have h_loc_9718 := h_loc_11127 L g
  refine ⟨⟨fun x => RationalBoxApproximation.wed_100 g ![x, 1], fun x => (h_loc_25156 _ (reduction_ne_zero_of_even x)).1, fun x => ?_,
    RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F, RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G, by rw [hE]; exact h_loc_13041, by rw [hE]; exact h_loc_7783, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |RationalBoxApproximation.wed_100 g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (h_loc_25156 _ (reduction_ne_zero_of_even x)).2.1
    nlinarith
  ·
    have hw : (![(RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F).eval x, (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F).eval x / (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval x, 1] : Fin 2 → L) =
        ((RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval x)⁻¹ • ![(RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F).eval x, (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show RationalBoxApproximation.wed_100 g ![(RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F).eval x / (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval x, 1] = (P.E : ℝ) * RationalBoxApproximation.wed_100 g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← h_loc_17714, hg', (h_loc_11490 J _ (reduction_ne_zero_of_even x)).2, hE]
    push_cast
    ring
  ·
    show ObservableFiltrationHypotheses (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * RationalBoxApproximation.wed_100 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact arithmetic_action_nonvanishing core_condition_22 linear_independence_eq hde g vanishing_of_many_curve_points_2 _ (eva_108 L g) h_loc_25156 hUg i₀ hi₀
  ·
    show ObservableFiltrationHypotheses (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * RationalBoxApproximation.wed_100 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact arithmetic_action_nonvanishing core_condition_22 linear_independence_eq hde g vanishing_of_many_curve_points_2 _ (eva_108 L g) h_loc_25156 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨h_loc_23247, exists_strip_exp_power⟩ := hvs ![x, 1] (reduction_ne_zero_of_even x)
    have eval_sum_smul_basis : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [eval_sum_smul_basis] at h_loc_23247 exists_strip_exp_power
    obtain ⟨c, hc, h_le_1258⟩ := exists_strip_exp_power J
    have hB : (![(RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F).eval (s x), (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.arithmeticAction_1^[J] ![x, 1] i) := by
      rw [← h_loc_17714, hg', h_le_1258]
    have hb1 := congrFun hB 1
    have analytic_polynomial_condition_of_special_linear := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at analytic_polynomial_condition_of_special_linear hb1
    refine ⟨?_, ?_, ?_⟩
    · show (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.arithmeticAction_1^[J] ![x, 1] 0 / f.arithmeticAction_1^[J] ![x, 1] 1) =
        (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.F).eval (s x) / (RationalBoxApproximation.vanishing_of_homogeneous_saturation g'.G).eval (s x)
      rw [analytic_polynomial_condition_of_special_linear, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * RationalBoxApproximation.wed_100 g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * RationalBoxApproximation.wed_100 g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * RationalBoxApproximation.wed_100 g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * RationalBoxApproximation.wed_100 f ![x, 1]) := by rw [h_loc_23247]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * RationalBoxApproximation.wed_100 f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         h_le_6417.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h h_loc_1026

end ArithmeticPolynomial_2
