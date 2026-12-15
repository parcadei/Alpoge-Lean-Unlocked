import P.TorsionCardLeDegreePow_M98350
import P.ExistsBihomogeneousCoordinates_M55603

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArithmeticPolynomial_2
open NumberFieldPolynomials_1 NumberFieldPolynomials_1.RationalBoxApproximation Polynomial NumberField Finset Module Height
open scoped Classical

def weierstrass_height_condition_8 (de : ℕ) (B D η : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de),
  (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, binary_map_height f x ≤ η * size f) →
    size f ≤ D * (finrank ℚ K : ℝ) * (1 + Real.log |((discr K : ℤ) : ℝ)|)

def weierstrass_degree_condition_for_torsion_bound (de c : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
  (∀ x ∈ T, binary_map_height f x ≤ size f / (c * finrank ℚ K ^ 1080 : ℕ)) → T.card ≤ c * finrank ℚ K ^ 1080

theorem analytic_index_list_holds_1 : lie_word_functional_list := graded_word_laws.ad_cube_apply_eq_ad_apply graded_word_laws.m0 (graded_word_laws.dot_product_singleton_words local_correction_hypotheses.integer_ring_criterion_of_saturation graded_word_laws.m0)

theorem analytic_index_list_holds : analytic_index_list_1 := graded_word_laws.number_field_polynomial_data_2 graded_word_laws.m0 analytic_index_list_holds_1

theorem arithmetic_coefficient_condition_holds_2 : bin_100 := graded_word_laws.condition_of_index_lists analytic_index_list_holds_1 analytic_index_list_holds

private theorem app_100 {s d w p C B : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (hC : 1 ≤ C) (hB : 0 < B) (hw : 1024 * d ≤ w)
    (hw' : 4 * C * B ≤ w) (hp : 1 ≤ p) (h : s ≤ B * d * (1 + d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5) + 2 * p))) :
    120 * (2 * C * s) ≤ w ^ 7 * p := by
  have tez_100 : 1024 ≤ w := by linarith
  have iterated_directional_deriv : d ≤ w := by linarith
  have a : B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) ≤ s / 2 := by
    rw [show B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) = 4 * C * B * d ^ 4 / w ^ 5 * (s / 2) by
      field_simp; ring]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
    calc 4 * C * B * d ^ 4 ≤ w * w ^ 4 := by gcongr
      _ = _ := by ring
  have b : d * (1 + d ^ 2 * (2 * p)) ≤ w * (w ^ 2 * p + w ^ 2 * (2 * p)) := by
    gcongr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hp
  have c : s ≤ 6 * B * (w ^ 3 * p) := by nlinarith [mul_le_mul_of_nonneg_left b hB.le]
  calc 120 * (2 * C * s) ≤ 120 * (2 * C * (6 * B * (w ^ 3 * p))) := by gcongr
    _ = 360 * 1 * (4 * C * B) * (w ^ 3 * p) := by ring
    _ ≤ w * w ^ 2 * w * (w ^ 3 * p) := by
        gcongr
        · linarith
        · exact one_le_pow₀ (by linarith)
    _ = _ := by ring

theorem card_le_pow_of_binary_map_height_bound {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : finite_ball_condition de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (exi_138 : weierstrass_height_condition_8 de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) (K : Type) [Field K] [NumberField K]
    (f : HomogeneousBinaryMap K de) (T : Finset (Option K)) (i W : ℕ) (hW : W = de ^ i) (h₀ : (c₀ + 1024) * finrank ℚ K ≤ W)
    (log_height_le_of_size_bound : hom_100 f ≤ 2 * size f) (cont_diff_at_smul_fderiv_apply : ∀ x ∈ T, binary_map_height f x ≤ size f / W ^ 1000)
    (exists_rational_intertwiner_of_weight_vanishing : ∀ σ σ' : K →+* Alg_100, σ ≠ σ' → ¬ WronskianValuationBounds σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) :
    T.card ≤ W ^ 1041 := by
  obtain ⟨eip_100, det_102, -⟩ := local_correction_hypotheses.arithmetic_and_local_generator_bounds
  have condition_of_index_lists := arithmetic_coefficient_condition_holds_2
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (condition_of_index_lists de hde K f ∅).1
  have n₁ : c₀ + 1024 ≤ W := (Nat.le_mul_of_pos_right _ d0).trans h₀
  have n₂ : 1024 * finrank ℚ K ≤ W := (Nat.mul_le_mul_right _ (by omega)).trans h₀
  have w₁ : B + 4 * C * D + η⁻¹ ≤ W := hc₀.trans (Nat.cast_le.2 (by omega))
  have tez_100 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have p₁ : 0 < 4 * C * D := by positivity
  have p₂ : 0 < η⁻¹ := inv_pos.2 hη
  by_cases hc : B < T.card
  swap
  · have : T.card ≤ W := by exact_mod_cast (not_lt.1 hc).trans (show B ≤ (W : ℝ) by linarith)
    exact this.trans (Nat.le_self_pow (by norm_num) _)
  have b := exi_138 K f ⟨T, hc, fun x hx => (cont_diff_at_smul_fderiv_apply x hx).trans (by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hη ?_) (by linarith)
    exact le_trans (by linarith) (le_self_pow₀ tez_100 (by norm_num)))⟩
  have l := eip_100 K (W ^ 513) _ (by have : 0 ≤ size f := by linarith
                                      positivity) exists_rational_intertwiner_of_weight_vanishing
  have k := app_100 (p := (W : ℝ) ^ 513) (w := W) d1 (by linarith : 0 ≤ size f) hC hD (by exact_mod_cast n₂) (by linarith)
    (one_le_pow₀ tez_100) (b.trans (by
      rw [Nat.cast_pow] at l
      gcongr))
  have log_104 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have i0 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hW; omega
  obtain ⟨g, hg, weierstrass_invariants_and_torsion_mem⟩ := (sup K f (2 * C * size f / finrank ℚ K) (by rw [log_104]; nlinarith)).1 (i * 520) (by omega)
  have hlo_145 : de ^ (i * 520) = W ^ 520 := by rw [pow_mul, ← hW]
  have := det_102 K _ (de ^ (i * 520)) T.eraseNone (by rw [log_104]; nlinarith)
    (by rw [log_104, hlo_145, Nat.cast_pow]; exact k.trans (le_of_eq (by rw [← pow_add]))) ⟨g, hg, fun x hx => weierstrass_invariants_and_torsion_mem x (by
      have a : wed_100 f ![x, 1] ≤ size f / W ^ 1000 := cont_diff_at_smul_fderiv_apply (some x) (mem_eraseNone.1 hx)
      have a' : size f / (W : ℝ) ^ 1000 ≤ size f / W ^ 520 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ tez_100 (by norm_num))
      rw [Set.mem_ofPred_eq, log_104, hlo_145, Nat.cast_pow]
      have a'' := (le_div_iff₀' (by positivity)).1 (a.trans a')
      nlinarith)⟩
  rw [hlo_145, ← pow_mul, card_eraseNone_eq_card_erase] at this
  have e := pred_card_le_card_erase (s := T) (a := none)
  have : 65 * W ^ (520 * 2) ≤ W ^ 1041 := by
    rw [pow_succ' W 1040]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem finite_set_height_bound {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : finite_ball_condition de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (exi_138 : weierstrass_height_condition_8 de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) :
    weierstrass_degree_condition_for_torsion_bound de (2 * (de * (c₀ + 1024)) ^ 1080) := by
  have t := graded_word_laws
  have condition_of_index_lists := arithmetic_coefficient_condition_holds_2
  have ha := card_le_pow_of_binary_map_height_bound hde hC sup hB hD hη exi_138 hc₀
  have hb := t.number_field_bound_of_joint_filtration local_correction_hypotheses.arithmetic_and_local_generator_bounds.2.2 t.m0 analytic_index_list_holds_1 analytic_index_list_holds t.core_condition_22 (t.number_field_polynomial_eq_1 t.m0 t.m1 analytic_index_list_holds_1) (t.algebra_identity_eq_1 t.m0)
    (t.exponent_condition t.m0) t.f1 t.f2 condition_of_index_lists de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have exists_preimage_of_mem_degree_zero : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  rw [← hA]
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, binary_map_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 from
    fun K _ _ f T hT => h _ K f T rfl hT
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := condition_of_index_lists de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, binary_map_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have eventually_zero_of_wronskian_eq_zero : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right eventually_zero_of_wronskian_eq_zero hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have cont_diff_at_smul_fderiv_apply : ∀ x ∈ T, binary_map_height f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 eventually_zero_of_wronskian_eq_zero) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases exists_rational_intertwiner_of_weight_vanishing : ∀ σ σ' : K →+* Alg_100, σ ≠ σ' → ¬ WronskianValuationBounds σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ cont_diff_at_smul_fderiv_apply exists_rational_intertwiner_of_weight_vanishing
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨σ, σ', hσ, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ cont_diff_at_smul_fderiv_apply hσ exists_rational_intertwiner_of_weight_vanishing with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have h_lt_1287 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (condition_of_index_lists de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos h_lt_1287 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

theorem weierstrass_degree_condition_for_torsion_bound.mono {de c c' : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (hc' : c ≤ c') (h : weierstrass_degree_condition_for_torsion_bound de c) :
    weierstrass_degree_condition_for_torsion_bound de c' := fun K _ _ f T hT =>
  (h K f T fun x hx => (hT x hx).trans (div_le_div_of_nonneg_left
    ((Nat.cast_nonneg _).trans (arithmetic_coefficient_condition_holds_2 de hde K f ∅).1)
    (Nat.cast_pos.2 (Nat.mul_pos hc (pow_pos finrank_pos _))) (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc')))).trans
      (Nat.mul_le_mul_right _ hc')

theorem weierstrass_degree_condition_for_torsion_bound.card_le_degree_pow {de c : ℕ} (hde : 2 ≤ de) (h : weierstrass_degree_condition_for_torsion_bound de c) (K : Type) [Field K] [NumberField K]
    (f : HomogeneousBinaryMap K de) (T : Finset (Option K)) (hT : ∀ x ∈ T, binary_map_point_condition f x) : T.card ≤ c * finrank ℚ K ^ 1080 := by
  have m0 := graded_word_laws.m0
  have condition_of_index_lists := arithmetic_coefficient_condition_holds_2
  have ad_cube_apply_eq_ad_apply := exists_bihomogeneous_coordinates hde
  refine h K f T fun x hx => ?_
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x) ≠ 0 ∧ wed_100 f (f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x)) = (de : ℝ) ^ n * wed_100 f (derivation_embedding_entry_1 x) := by
    intro n
    induction n with
    | zero => exact ⟨WittCoordinateLift.reduction_ne_zero_of_even x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(ad_cube_apply_eq_ad_apply K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (ad_cube_apply_eq_ad_apply K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : wed_100 f (derivation_embedding_entry_1 x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [binary_map_height_eq, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (condition_of_index_lists de hde K f ∅).1) (Nat.cast_nonneg _)

open InvariantPolynomialCorrespondence in
theorem weierstrass_degree_condition_for_torsion_bound.size_div_pow_le_binary_height {de c : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (h : weierstrass_degree_condition_for_torsion_bound de c) (K : Type) [Field K]
    [NumberField K] (f : HomogeneousBinaryMap K de) (x : Option K) (hx : ¬ binary_map_point_condition f x) :
    size f / (de : ℝ) ^ (2 * c * finrank ℚ K ^ 1080) ≤ binary_map_height f x := by
  have t := graded_word_laws
  have ad_cube_apply_eq_ad_apply := exists_bihomogeneous_coordinates hde
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (arithmetic_coefficient_condition_holds_2 de hde K f ∅).1
  have h := h K f
  have is_compatible_lie_extension : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h is_compatible_lie_extension ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, binary_map_height f ((prime_degree_bounds_map_cast_int_matrix f)^[n] x) = (de : ℝ) ^ n * binary_map_height f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', binary_map_height_eq, prime_degree_bounds_map_cast_int_matrix.eq_1 f ((prime_degree_bounds_map_cast_int_matrix f)^[n] x),
        (ad_cube_apply_eq_ad_apply K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (WittCoordinateLift.reduction_ne_zero_of_even _))).2.2.2.2.2, (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even _)).2.2.2.1,
        ← binary_map_height_eq, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (prime_degree_bounds_map_cast_int_matrix f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 is_compatible_lie_extension)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (orbit_condition_of_iterate_collision f x hmn e), card_range] at this
  omega

open InvariantPolynomialCorrespondence in
theorem weierstrass_degree_condition_for_torsion_bound.torsion_card_le_degree_pow {c : ℕ} (h : weierstrass_degree_condition_for_torsion_bound 4 c) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : Finset W.toAffine.Point) (hT : ∀ P ∈ T, IsOfFinAddOrder P) :
    T.card ≤ 2 * c * finrank ℚ K ^ 1080 := by
  have h := h.card_le_degree_pow (by norm_num)
  have it : ∀ (P : W.toAffine.Point) n, (prime_degree_bounds_map_cast_int_matrix (exists_theta_fourth_power_expansion_1 W))^[n] (adapted_coordinate_lift P.xRep) = adapted_coordinate_lift (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, coordinate_lift_double, pow_succ', mul_smul, two_smul]
  have a := h K (exists_theta_fourth_power_expansion_1 W) (T.image fun P => adapted_coordinate_lift P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact orbit_condition_of_iterate_collision _ _ hmn (by rw [it, it, e])
  have back : ∀ P : W.toAffine.Point, derivation_embedding_entry_1 (adapted_coordinate_lift P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg derivation_embedding_entry_1 (WittCoordinateLift.adapted_lift_embedding none)
    | some x y h => exact congrArg derivation_embedding_entry_1 (WittCoordinateLift.adapted_lift_embedding (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => adapted_coordinate_lift P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg derivation_embedding_entry_1 (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)


end ArithmeticPolynomial_2
