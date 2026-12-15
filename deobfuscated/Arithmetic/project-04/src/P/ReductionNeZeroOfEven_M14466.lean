import P.WedgeDerivativePullbackSmul_M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.M
open Polynomial NumberField Height Module

theorem reduction_ne_zero_of_even {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem arithmetic_action_derivative_compatibility {K : Type} [Field K] [NumberField K] {de : ℕ} (f : HomogeneousBinaryMap K de)
    (eva_108 : ∀ v : Fin 2 → K, v ≠ 0 → f.arithmeticAction_1 v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → RationalBoxApproximation.wed_100 f (f.arithmeticAction_1 v) = de * RationalBoxApproximation.wed_100 f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.arithmeticAction_1^[i] v ≠ 0 ∧ RationalBoxApproximation.wed_100 f (f.arithmeticAction_1^[i] v) = (de : ℝ) ^ i * RationalBoxApproximation.wed_100 f v := by
  intro i
  induction i with
  | zero => intro v wed_100; simp [wed_100]
  | succ i ih =>
    intro v wed_100
    obtain ⟨h1, h2⟩ := ih v wed_100
    rw [Function.iterate_succ_apply']
    exact ⟨eva_108 _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem arithmetic_action_nonvanishing (core_condition_22 : RationalBoxApproximation.valued_number_field_extension_property) (linear_independence_eq : RationalBoxApproximation.observable_filtration_of_binary_height_bound) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : HomogeneousBinaryMap K de) (vanishing_of_many_curve_points_2 V : ℝ)
    (eva_108 : ∀ v : Fin 2 → K, v ≠ 0 → f.arithmeticAction_1 v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ RationalBoxApproximation.wed_100 f v ∧ |RationalBoxApproximation.wed_100 f v - logHeight v| ≤ vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 f ∧
      RationalBoxApproximation.wed_100 f (f.arithmeticAction_1 v) = de * RationalBoxApproximation.wed_100 f v)
    (hV : 4 * vanishing_of_many_curve_points_2 * RationalBoxApproximation.hom_100 f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    ObservableFiltrationHypotheses V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * RationalBoxApproximation.wed_100 f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := core_condition_22 K de i f
  refine linear_independence_eq K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, exists_strip_exp_power⟩ := arithmetic_action_derivative_compatibility f eva_108 (fun v wed_100 => (h3 v wed_100).2.2) i _ (reduction_ne_zero_of_even x)
  obtain ⟨h0, hab, -⟩ := h3 _ (reduction_ne_zero_of_even x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * RationalBoxApproximation.wed_100 f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [exists_strip_exp_power] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem denominator_and_pencil_ne_zero {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem arithmetic_polynomial_of_box_field (m0 : RationalBoxApproximation.integer_exponent_data) (ad_cube_apply_eq_ad_apply : RationalBoxApproximation.lie_word_functional_list) (core_condition_22 : RationalBoxApproximation.valued_number_field_extension_property) (linear_independence_eq : RationalBoxApproximation.observable_filtration_of_binary_height_bound) (polynomial_property_1 : RationalBoxApproximation.arithmetic_polynomial_hypothesis_4) (number_field_polynomial_eq_1 : RationalBoxApproximation.number_field_polynomial_lifting) :
    RationalBoxApproximation.arithmetic_polynomial_condition_5 := by
  intro de hde
  obtain ⟨vanishing_of_many_curve_points_2, matrix_geometry_identity, h3⟩ := ad_cube_apply_eq_ad_apply de hde
  refine ⟨4 * vanishing_of_many_curve_points_2, by linarith, ?_⟩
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

end NumberFieldPolynomials_1.M
