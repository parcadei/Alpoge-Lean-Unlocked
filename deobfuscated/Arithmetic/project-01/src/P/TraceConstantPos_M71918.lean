import P.InfinitePlaceCoordinateBound_M37371

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.One (lead local_section_absolute_value_condition)
open AbcStatement_1 (ht)

namespace infinite_place_coordinate_bound_1
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_1 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)]

omit [NumberField F] in
theorem log_discriminant_nonneg_3 (K : Type) [Field K] [NumberField K] : 0 ≤ log_discriminant K := by
  unfold log_discriminant
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem logarithmic_field_height_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ logarithmic_field_height K := by
  unfold logarithmic_field_height
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), log_discriminant_nonneg_3 K]

theorem trace_constant_pos (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) {g : ℕ} (hg : 0 < g) : 0 < hom_congruence_of_trace_nondegenerate 0 2 g :=
  hg.trans_le (((exists_bihomogeneous_coordinates 0).2.2 (power_growth_bound 0) (exists_bihomogeneous_coordinates 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem eventually_one_le_scale_mul (d : NumberFieldBoundParameters F s r) : 1 ≤ d.eval_weighted_homogeneous_scale :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem absolute_value_constant_pos (d : NumberFieldBoundParameters F s r) (blo_104 : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.absolute_value_constant := by
  unfold NumberFieldBoundParameters.absolute_value_constant NumberFieldBoundParameters.eval_weighted_homogeneous_scale
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem mul_inv_pow_le_of_log_le {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem le_ceil_div_mul {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem real_place_shape_bound {φ : Type} (d : NumberFieldBoundParameters F s r) (ch : OrderedIndexShapes s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.absolute_value_constant) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)} (val_151 : κ.kind ≠ 1) (h_loc_17422 : κ.real = true) (sec_103 : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.indexed_valuation_matrix ch κ sec_103 l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [NumberFieldBoundParameters.indexed_valuation_matrix, valuative_matrix]
  simp only [val_151, NumberFieldBoundParameters.bool_scalar, h_loc_17422, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have aev_102 : (0 : ℝ) < d.eval_weighted_homogeneous_scale := by exact_mod_cast eventually_one_le_scale_mul d
  by_cases hk : (k : ℕ) < sec_103 ∧ (k : ℕ) < s
  · refine mul_inv_pow_le_of_log_le (A := max (d.L ⟨k, hk.2⟩) 0) ?_ aev_102 ?_
    · simp only [NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [NumberFieldBoundParameters.size, hk, and_self, ↓reduceDIte]
      exact le_ceil_div_mul hℓ
  · refine mul_inv_pow_le_of_log_le (A := 0) ?_ aev_102 ?_
    · simp only [NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [NumberFieldBoundParameters.size, hk, ↓reduceDIte, zero_add]
      exact le_ceil_div_mul hℓ

omit [NumberField F] in
theorem valuation_cover_entries_le_one (h_arg_12522 : local_section_absolute_value_condition) (h_arg_9445 : absolute_value_comparison_1) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((valuation_cover_of_finite_data M (matrix_row_equiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((valuation_cover_of_finite_data M (matrix_row_equiv w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · set τ := matrix_row_equiv w M
    obtain ⟨Y, B, h_loc_22259⟩ := h_arg_9445 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => matrix_factorization_condition M τ p.1 p.2) ⟨(Y, B), h_loc_22259⟩
    have hτ : ∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := h_arg_12522 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end infinite_place_coordinate_bound_1
open infinite_place_coordinate_bound_1

theorem infinite_place_coordinates_bounded : infinite_place_coordinate_bound_1 := by
  intro exists_bihomogeneous_coordinates h_arg_12522 h_arg_9445 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, h_loc_10976, -, hKW, -, -, h_le_8422, -, -, blo_104, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨h_loc_11874, h_loc_17422, h_loc_20196, huw, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := hinf w
  have h_mem_1062 := (hu true).1
  obtain ⟨h_loc_8965, horder⟩ := hC.2.1 (d.infinite_place_bounds_1 w) h_loc_11874
    fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.infinite_place_bounds_1 w) j)
  replace h_loc_8965 : ch.shape (d.infinite_place_label_1 ch w) = d.infinite_place_bounds_1 w := h_loc_8965
  replace horder : ch.order (d.infinite_place_label_1 ch w) =
      fun j : Fin (s + 1) => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.infinite_place_bounds_1 w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans h_le_8422)
  have h_loc_9611 : (1 : ℝ) ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by exact_mod_cast trace_constant_pos exists_bihomogeneous_coordinates hg
  have h_loc_7132 : 0 < d.J := by
    have h1 := one_le_height_1 c
    have h2 := logarithmic_field_height_nonneg F
    nlinarith
  have hℓ := absolute_value_constant_pos d h_loc_7132 (by omega) (by omega)
  have val_151 : (d.infinite_place_bounds_1 w).kind ≠ 1 := by rw [h_loc_20196]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumberFieldBoundParameters.chart_matrix_pair, h_loc_8965, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact valuation_cover_entries_le_one h_arg_12522 h_arg_9445
      (real_place_shape_bound d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) val_151 h_loc_17422 j₀)
  have h_loc_7991 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422] using huw
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422] using (parabolic_lie_automorphism_exp_of_nilpotent_ad l).1
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, h_loc_20196, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (parabolic_lie_automorphism_exp_of_nilpotent_ad l).2 using 2
    simp only [pow_one, zpow_add₀ h_mem_1062, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_loc_7991.1 _ _ | simp
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_loc_7991.1 _ _ | simp
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, NumberFieldBoundParameters.bool_scalar, h_loc_8965, h_loc_17422,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast eventually_one_le_scale_mul d)
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using h_loc_7991.2 q.1 q.2

end w_arith.FixedDegree_1
