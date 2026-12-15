module
public import P.FiniteSupportPositiveLog_M07818
public import P.IsAlgebraicOverAdjoinTranscendenceBasi_M93627

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Finset

section CommonModulusApproximation_1
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_le_zero_of_zero_or_one {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

private theorem submodule_limit_model_height_nonneg {t y f : K} {g : ℕ} {H : ℝ} (h : SubmoduleLimitModel F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, h_loc_8034, -, -⟩ := h
  have := h_loc_8034 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem limit_model_left_generator (t y : K) : SubmoduleLimitModel F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => height_le_zero_of_zero_or_one ?_,
    fun j => height_le_zero_of_zero_or_one ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem limit_model_right_generator (t y : K) : SubmoduleLimitModel F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => height_le_zero_of_zero_or_one ?_,
    fun j => height_le_zero_of_zero_or_one ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem limit_model_mul_pow {t y f : K} {g j : ℕ} {H : ℝ} (h : SubmoduleLimitModel F t y g H f) (hj : j ≤ g) :
    SubmoduleLimitModel F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := submodule_limit_model_height_nonneg h
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_le_2249.trans (by omega), fun i l => ?_, h_ne_zero_85, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact h_loc_8034 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem aeval_mem_of_integral_coeffs (O : poi_100 F K) {t : K} (h_mem_1748 : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem h_mem_1748 n)

omit [NumberField F] in
private theorem eval₂_mem (O : poi_100 F K) {t y : K} (h_mem_1748 : t ∈ O.1) (h_mem_1530 : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (aeval_mem_of_integral_coeffs O h_mem_1748 c) (O.1.pow_mem h_mem_1530 n)

private theorem exists_denominator_for_regular_values (hV : ded_100) {t y f : K} {g : ℕ} {H : ℝ} (h : SubmoduleLimitModel F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ SubmoduleLimitModel F t y g H b ∧
      ∀ O : poi_100 F K, t ∈ O.1 → y ∈ O.1 → value_1 O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := submodule_limit_model_height_nonneg h
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  have h_exists_12 : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, h_exists_12, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [h_le_2249]
  · rw [coeff_C]; split_ifs
    · exact h_ne_zero_85 l
    · rw [coeff_zero, AbcStatement_1.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (height_le_zero_of_zero_or_one (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O h_mem_1748 h_mem_1530 hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ h_exists_12]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O h_mem_1748 h_mem_1530 A)

end CommonModulusApproximation_1

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem theta_eq_base_mul_eval (hV : ded_100) (O : poi_100 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    value_1 O (a * b) = value_1 O a * value_1 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem derivation_vanishes_of_empty_support (hV : ded_100) (O : poi_100 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (analytic_polynomial_condition_of_special_linear : value_1 O b ≠ 0) : b⁻¹ ∈ O.1 ∧ value_1 O (a / b) = value_1 O a / value_1 O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have pri_105 : b⁻¹ ∈ O.1 := hinv b analytic_polynomial_condition_of_special_linear
  refine ⟨pri_105, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply analytic_polynomial_condition_of_special_linear
    simpa using hc 0
  have hv1 : value_1 O (1 : K) = 1 := by simpa using hc 1
  have h1 := theta_eq_base_mul_eval hV O hb pri_105
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, theta_eq_base_mul_eval hV O ha pri_105, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem encard_bi_union_le_iterate {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem nat_degree_det_le_card_mul {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem arithmetic_le_iterate_succ (h_loc_12207 : iterate_and_jump_growth_laws) {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, h_mem_1736, -⟩ := h_loc_12207 G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, abv_100⟩ := h_mem_1736 i b x y hx hy
    exact ⟨h1, h2, h3, abv_100⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem period_series_relation (h_loc_12207 : iterate_and_jump_growth_laws) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := arithmetic_le_iterate_succ h_loc_12207 hG g
  have symmetric_shear_conjugation : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) symmetric_shear_conjugation
  have a1 : G g ≤ G^[1] g := (cl 0 g g symmetric_shear_conjugation symmetric_shear_conjugation).2.2.2
  have h_loc_11694 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have h_le_5303 : 2 * g ≤ G^[2] g := (cl 1 2 g h_loc_11694 g1).2.1
  have h_le_8592 : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g h_le_5303 (up 0 2 g (by norm_num) symmetric_shear_conjugation)).2.1
  have le_one_sub_inv_mul : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ h_le_8592 (up 2 3 _ (by norm_num) h_le_5303)).2.1
  have iterate_two_pow_le_ack : G (2 * g) ≤ G^[3] g := (cl 2 _ _ h_le_5303 h_le_5303).2.2.2
  have polynomial_matrix_data_1 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ iterate_two_pow_le_ack iterate_two_pow_le_ack).2.2.2
  have iterate_ack_le_higher_ack : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ polynomial_matrix_data_1 polynomial_matrix_data_1).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have mul_vec_eq_zero_of_det_ne_zero : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) le_one_sub_inv_mul)).1
  have determinant_product_equations_of_pos : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ mul_vec_eq_zero_of_det_ne_zero (up 3 8 _ (by norm_num) iterate_two_pow_le_ack)).1
  have det_102 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ determinant_product_equations_of_pos (up 5 9 _ (by norm_num) iterate_ack_le_higher_ack)).1
  have dominates_ackermann_of_graded_generators := (cl 10 _ _ det_102 (up 5 10 _ (by norm_num) iterate_ack_le_higher_ack)).1
  exact (up 11 99 _ (by norm_num) dominates_ackermann_of_graded_generators).trans (hG' g)

private theorem pol_103 (h_loc_12207 : iterate_and_jump_growth_laws) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := arithmetic_le_iterate_succ h_loc_12207 hG g
  have symmetric_shear_conjugation : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) symmetric_shear_conjugation
  have a1 : G g ≤ G^[1] g := (cl 0 g g symmetric_shear_conjugation symmetric_shear_conjugation).2.2.2
  have h_loc_11694 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have map_one_intertwine_iff : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have quartic_field_relation : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have h_le_5303 : 2 * g ≤ G^[2] g := (cl 1 2 g h_loc_11694 g1).2.1
  have iterate_two_pow_le_ack : G (2 * g) ≤ G^[3] g := (cl 2 _ _ h_le_5303 h_le_5303).2.2.2
  have polynomial_matrix_data_1 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ iterate_two_pow_le_ack iterate_two_pow_le_ack).2.2.2
  have iterate_ack_le_higher_ack : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ polynomial_matrix_data_1 polynomial_matrix_data_1).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) h_loc_11694) iterate_ack_le_higher_ack).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) map_one_intertwine_iff) iterate_two_pow_le_ack).1
  have curve_point_vanishing_of_fiber_hypotheses : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ polynomial_matrix_data_1 c2).2.1
  have integer_ring_criterion_of_saturation : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) h_loc_11694)
      curve_point_vanishing_of_fiber_hypotheses).1
  have curve_point_bound_of_auxiliary_bounds : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ integer_ring_criterion_of_saturation (up 1 6 _ (by norm_num) a1)).1
  have valuation_extension_of_approximation : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 quartic_field_relation).2.2.1
  have polynomial_reduction_of_finite_count : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ curve_point_bound_of_auxiliary_bounds (up 2 7 _ (by norm_num) valuation_extension_of_approximation)).1
  have polynomial_criterion_of_valuation_bounds := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) polynomial_reduction_of_finite_count).2.1
  exact (up 9 99 _ (by norm_num) polynomial_criterion_of_valuation_bounds).trans (hG' g)

private theorem le_lift_of_height_bound (h_loc_12207 : iterate_and_jump_growth_laws) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := arithmetic_le_iterate_succ h_loc_12207 hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section pointed_polynomial_specialization_condition
variable {L F : Type} [Field L] [Field F]

private theorem val_100 (z : FieldValuedPoint L F) : z.val 1 = 1 := by
  simp only [FieldValuedPoint.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem residue_congr_mul (z : FieldValuedPoint L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [FieldValuedPoint.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem map_inv_of_mem (z : FieldValuedPoint L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← residue_congr_mul z hx hx', mul_inv_cancel₀ h0, val_100]
  exact eq_inv_of_mul_eq_one_right h

private theorem val_aeval_div (z : FieldValuedPoint L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, residue_congr_mul z hx hy', map_inv_of_mem z hy hy' h0, div_eq_mul_inv]

end pointed_polynomial_specialization_condition

theorem intermediate_field_absolute_value_bound_1 : number_field_height_condition_14 := by
  classical
  intro h_loc_12207 hV hlo_136 G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.has_100
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h_loc_107 : 0 ≤ H₀ := by
    have h0 : 0 ≤ height_1 P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := h_loc_12207 G hlift.1
  obtain ⟨hli, -, h_le_472, -, -⟩ := hlo_136 F K 𝓑
  have h_le_1152 : 1 < Fintype.card 𝓑.sta_100 := lt_of_lt_of_le (by norm_num) (hgen.trans h_le_472)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card h_le_1152
  have h_ne_zero_420 : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ h_ne_zero_420, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have h_loc_9630 : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := derivation_transcendental_ne_zero hK 𝓑.D 𝓑.derivation_eq hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans h_le_472).trans hS.card_le
  have h_loc_5581 : ∀ a, SubmoduleLimitModel F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    limit_model_mul_pow (hS.basis a.1).2 (by have := a.2.isLt; have := hS.degree_le_card_standard_monomials a.1; omega)
  have h_loc_3908 : SubmoduleLimitModel F 𝓑.t y (2 * g) H₀ 𝓑.t := submodule_limit_model_mono_1 (limit_model_left_generator _ _) (by omega) h_loc_107
  have h_loc_4497 : SubmoduleLimitModel F 𝓑.t y (2 * g) H₀ y := submodule_limit_model_mono_1 (limit_model_right_generator _ _) (by omega) h_loc_107
  have exists_weighted_homogeneous_monic_relation : ∀ n, g ≤ n → DegreeLe_1 P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.derivation_eq (exists_weighted_homogeneous_monic_relation n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have h_loc_14710 : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have h_le_3335 : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : SubmoduleLimitModel F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (h_loc_5581 a₀) (h_loc_5581 a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have h_loc_5812 : SubmoduleLimitModel F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (submodule_limit_model_mono_1 (h_loc_5581 a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have h_loc_19996 := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      h_le_3335)
  have h_mem_1411 := (h_loc_19996.2 _ _ h_loc_5812 (submodule_limit_model_mono_1 h_loc_3908 (hg₂.trans hg₃) (hH₂.trans h_le_3335))).2.2 h_loc_9630
  have h_loc_14112 := (h_loc_19996.2 _ _ h_loc_5812 (submodule_limit_model_mono_1 h_loc_4497 (hg₂.trans hg₃) (hH₂.trans h_le_3335))).2.2 h_loc_9630
  have h_le_8020 := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (h_loc_5581 a₀) (h_loc_5581 a₀)).2.1 h_ne_zero_420
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose h_loc_8340 h_arg_2775 h_arg_9215 h_arg_10442 using fun l => exists_denominator_for_regular_values hV (hS.basis l).1 𝓑.transcendental
  choose norm_sq_mul_pow_le_sum_of_squares h_loc_18012 h_arg_2869 h_arg_7527 using fun l => exists_denominator_for_regular_values hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, h_loc_23822, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with h_arg_11185
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with h_arg_11570
  let B₁ : Set (poi_100 F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (poi_100 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | value_1 O (h_loc_8340 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) < ht (value_1 O (h_loc_8340 l))}
  let B₃ : Set (poi_100 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | value_1 O (norm_sq_mul_pow_le_sum_of_squares l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) < ht (value_1 O (norm_sq_mul_pow_le_sum_of_squares l))}
  let B₄ : Set (poi_100 F K) := {O | Δ.eval (value_1 O 𝓑.t) = 0}
  let h_loc_644 : Set (poi_100 F K) := {O | value_1 O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) < ht (value_1 O (𝓑.s a₀))}
  let h_loc_22802 : Set (poi_100 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (value_1 O r')) < ht (value_1 O 𝓑.t)}
  let h_loc_8878 : Set (poi_100 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (value_1 O r')) < ht (value_1 O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (encard_bi_union_le_iterate _ _ _ fun l _ => (hR₁.2 _ _ (h_arg_9215 l) (h_arg_9215 l)).2.1 (h_arg_2775 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (encard_bi_union_le_iterate _ _ _ fun l _ => (hR₁.2 _ _ (h_arg_2869 l) (h_arg_2869 l)).2.1 (h_loc_18012 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : poi_100 F K | value_1 O 𝓑.t = c} := by
      intro O hO
      have h_loc_12522 : Δ.eval (value_1 O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (Med_100.period_table_det_ne_zero 𝓑)).2
          h_loc_12522)) rfl
    have h_le_7344 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := nat_degree_det_le_card_mul (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.transition_compatibility l l' 0 h0
          have h2 := hS.degree_le_card_standard_monomials l
          have h3 := hS.degree_le_card_standard_monomials l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_le_7344)
    refine (Set.encard_le_encard hsub).trans ((encard_bi_union_le_iterate _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have h_loc_11719 : h_loc_644.encard ≤ G (2 * g) := h_le_8020
  have h_loc_21644 : h_loc_22802.encard ≤ G g₃ := h_mem_1411
  have h_le_340 : h_loc_8878.encard ≤ G g₃ := h_loc_14112
  have homogeneous_component_eq_self_1 := le_lift_of_height_bound h_loc_12207 hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ h_loc_644 ∪ h_loc_22802 ∪ h_loc_8878, hcard.trans homogeneous_component_eq_self_1, fun u hu => ⟨(h_loc_23822 u hu).1,
    submodule_limit_model_mono_1 (h_loc_23822 u hu).2 homogeneous_component_eq_self_1 (mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_component_eq_self_1) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_component_eq_self_1) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (poi_100 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (period_series_relation h_loc_12207 hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        h_loc_11719) h_loc_21644) h_le_340
  · intro L _ _ D ι z O S' E hO h_mem_1253 bounded_integral_weighted_coeff hD h_loc_1977 h_ne_zero_387 hS' hE h_loc_18716
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, abv_100⟩, h7⟩ := hO
    obtain ⟨h_mem_1748, h_mem_1530, derivation_mem_2⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have h_mem_330 : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      h_arg_10442 l O h_mem_1748 h_mem_1530 fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_loc_23334 : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      h_arg_7527 l O h_mem_1748 h_mem_1530 fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_mem_25 : Δ.eval (value_1 O 𝓑.t) ≠ 0 := h4
    have h_ne_zero_1141 : value_1 O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have h_le_526 : ht (value_1 O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (value_1 O r')) := not_lt.1 abv_100
    have h_le_8573 : ht (value_1 O y) ≤ G g₃ * (1 + H₃ + ht (value_1 O r')) := not_lt.1 h7
    have h_loc_7349 : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem h_mem_1748 _) (h_loc_23334 _)
    have h_loc_10328 : Int_103 𝓑 y (ht (value_1 O 𝓑.t) + ht (value_1 O y) + ∑ l, ht (value_1 O (𝓑.ω l)) +
        ∑ l, ht (value_1 O (𝓑.dual l))) O := by
      have h_loc_968 : 0 ≤ ∑ l, ht (value_1 O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
      have has_matrix_derivative_at_ratio : 0 ≤ ∑ l, ht (value_1 O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
      have exc_101 := ht_nonneg_of_number_field (value_1 O 𝓑.t)
      have hy0 := ht_nonneg_of_number_field (value_1 O y)
      refine ⟨derivation_mem_2, h_mem_25, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨h_mem_1748, by linarith⟩
      · exact ⟨h_mem_1530, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (value_1 O (𝓑.ω l))) (fun _ _ => ht_nonneg_of_number_field _)
          (Finset.mem_univ l)
        exact ⟨h_mem_330 l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (value_1 O (𝓑.dual l))) (fun _ _ => ht_nonneg_of_number_field
          _)
          (Finset.mem_univ l)
        exact ⟨h_loc_23334 l, by linarith⟩
    have hq : ∀ u ∈ Ξ, value_1 O (𝓑.D u / u) = value_1 O (𝓑.D u) / value_1 O u := fun u hu =>
      (derivation_vanishes_of_empty_support hV O (h_ne_zero_387 u hu).2.1 (h_ne_zero_387 u hu).1 (h_ne_zero_387 u hu).2.2).2
    have h_loc_3417 : value_1 O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ h_loc_10328 fun u hu => (h_ne_zero_387 u hu).2.2
    have h_loc_12721 := exists_uniform_absolute_value_control Ξ (fun u => value_1 O (𝓑.D u) / value_1 O u) (fun u w => w
        (value_1 O u) = 1)
      (x₁ := value_1 O (𝓑.s a₁)) h_ne_zero_1141 S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν h_loc_19967 => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν h_loc_19967
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have h_loc_22856 : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = value_1 O (𝓑.D u) / value_1 O u := by
          intro u hu
          obtain ⟨h_mem_540, h_mem_366, hu0⟩ := h_ne_zero_387 u hu
          have e1 := h_mem_1253 u h_mem_540
          have e2 := h_mem_1253 _ h_mem_366
          have h_ne_zero_268 : u ≠ 0 := fun h => hu0 (by rw [h, h_loc_3417])
          have h_loc_22390 : ι u ≠ 0 := (map_ne_zero ι).2 h_ne_zero_268
          rw [hD u, val_aeval_div z e2.1 e1.1 (h_loc_1977 _ e1.1 (by rw [e1.2]; exact hu0)) h_loc_22390, e1.2, e2.2]
        have eval2_smul_of_is_homogeneous := h_loc_18716 (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(bounded_integral_weighted_coeff c).2] at this
              exact this.le
            rw [(h_mem_1253 _ (h_ne_zero_387 _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at eval2_smul_of_is_homogeneous
        convert eval2_smul_of_is_homogeneous using 2 <;> funext v
        · exact (h_loc_22856 _ (ha v)).symm
        · exact (h_loc_22856 _ (hb v)).symm)
    have hrv : value_1 O r' = value_1 O (𝓑.s a₁) / value_1 O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (derivation_vanishes_of_empty_support hV O (h_loc_7349 a₁) (h_loc_7349 a₀) h_ne_zero_1141).2
    have lie_103 : (0 : ℝ) ≤ G g := by positivity
    have h_mem_2436 : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg lie_103 (by
                linarith))
    have exh_100 : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have h_mem_2136 : ht (value_1 O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left h_mem_2436 lie_103]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast pol_103 h_loc_12207 hlift g
    have h_loc_20241 : (0 : ℝ) ≤ g₃ := by positivity
    have h_loc_3969 : (0 : ℝ) ≤ G (2 * g) := by positivity
    have h_ne_zero_861 : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (value_1 O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [h_arg_11570]
      nlinarith [mul_nonneg h_loc_20241 h_loc_107, mul_nonneg h_loc_20241 hE, mul_nonneg (mul_nonneg h_loc_20241 h_loc_3969) hE,
        mul_nonneg lie_103 h_loc_107, mul_nonneg lie_103 hE, mul_nonneg (pow_nonneg lie_103 3) hE]
    calc ht (value_1 O 𝓑.t) + ht (value_1 O y) ≤ 2 * G g₃ * (1 + H₃ + ht (value_1 O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end Corollaries_1.Curves_1
