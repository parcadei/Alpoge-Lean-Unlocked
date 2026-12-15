import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace arithmetic_bound_of_generators
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem valuation_base_change_of_order_one {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem uniform_mordell_bound_empty (G : ValuationChainHypotheses) {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F)
    (x : C.FieldValuedPoint) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.uniform_mordell_bound_1 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).uniform_mordell_bound_1 S := fun l hl => by
  have := ((G.residue_field_specialization F C x (FinitePlace.mk l) _ (valuation_base_change_of_order_one l)).1).mp (hS l hl)
  simpa [Pair.prime_field_compatibility] using this

theorem log_norm_sum_and_discr_nonneg {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem bivariate_height_nonneg_3 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ bivariate_height_1 G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem app_100 {D X Y SignedConeAction q e f d A constantZero_1 c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (eq_zero_of_rat_mul_integral : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : SignedConeAction ≤ A * X + A * Y + A)
    (h_loc_23814 : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + constantZero_1)) +
      δ * (c * (e * SignedConeAction + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|constantZero_1| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have h_ne_zero_861 : 0 ≤ A' := le_max_right _ _
  have h_loc_18478 : A ≤ A' := le_max_left _ _
  have has_matrix_derivative_at_ratio : 0 ≤ d := eq_zero_of_rat_mul_integral.trans hfd
  have hlo_118 : 0 ≤ R := by positivity
  have h_loc_23855 : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have h_le_837 : SignedConeAction ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right h_loc_18478 hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right h_loc_18478 hY
    linarith
  have h_le_8602 : 0 ≤ δ * c * e := by positivity
  have constraint_indicator_product : δ * c * e * SignedConeAction ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left h_le_837 h_le_8602
  have h_loc_3709 : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have tan_101 : 0 ≤ q := hq ▸ mul_nonneg he eq_zero_of_rat_mul_integral
  have joint_observable_filtration : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left h_loc_3709 (by positivity)
  have binary_cubic_value_1 : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') tan_101).trans
      (mul_le_mul_of_nonneg_left h_loc_3709 (abs_nonneg _))
  have dedekind_weierstrass_of_integrality : k * m * e * constantZero_1 ≤ k * m * e * |constantZero_1| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have analytic_polynomial_hypothesis_1 : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right h_loc_23814 hexy
  have h_loc_14761 : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have analytic_mv_polynomial_condition_2 : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left h_loc_14761 hk
  have PolynomialMatrices_5 : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|constantZero_1| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |constantZero_1| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, h_loc_23855]
  nlinarith [key, constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1, dedekind_weierstrass_of_integrality, analytic_polynomial_hypothesis_1, analytic_mv_polynomial_condition_2, PolynomialMatrices_5]

end arithmetic_bound_of_generators

theorem arithmetic_bound_of_generators : separation_condition := by
  intro hG h_le_822 hCB h_mem_2065 g h_loc_15655 hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, h_loc_13265⟩ := h_mem_2065 Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with h_arg_13908
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have h_loc_23855 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε h_loc_23855) hden
  have h_loc_23814 : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨constantZero_1, hB0⟩ := h_loc_15655 d (ε / 2) (by positivity)
  refine ⟨|constantZero_1| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, h_loc_9730, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', h_arg_7353, h_le_837⟩ := h_le_822 F E C C' p n z G hbc h_loc_9730
  let φ : Φ.DifferentialMatrixModel E := ⟨C', t, i, hpb⟩
  have hcell := h_loc_13265 E φ x' z' G' a b h_arg_7353 ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.residue_degree_eq_finrank_of_surjective]) hbc hx (arithmetic_bound_of_generators.uniform_mordell_bound_empty hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (bivariate_height_1 G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (arithmetic_bound_of_generators.bivariate_height_nonneg_3 G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := arithmetic_bound_of_generators.log_norm_sum_and_discr_nonneg S
  have h_loc_3154 : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [h_le_837, h_loc_3154] at key
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact arithmetic_bound_of_generators.app_100 (q := Module.finrank F E * Module.finrank ℚ F) h_loc_23855 val_151 hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG h_loc_23814
    key

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
