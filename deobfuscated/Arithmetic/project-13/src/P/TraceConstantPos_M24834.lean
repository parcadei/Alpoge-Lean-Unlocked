import P.RadicalMapMaximalIdealOfReducedFibers_M83655
import P.MajorantIterateMono_M58209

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

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.RelativeForm_1 w_arith.RelativeForm_1.polynomial_height_condition_37 finite_place_coordinate_bound
open w_arith.One (lead local_section_absolute_value_condition)

namespace is_polynomial_constraint
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem valuative_matrix_entry_bound {w : FinitePlace F} {κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_loc_1720 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (valuative_matrix κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := weighted_coordinate_left_inverse (Int.cast_ne_zero.2 (h_loc_1720 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [valuative_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, weighted_coordinate_matrix,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact finite_prime_value_le_one w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [valuative_matrix, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem valuation_cover_entries_le_one (h_arg_12522 : local_section_absolute_value_condition) (h_arg_9445 : absolute_value_comparison_1) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((valuation_cover_of_finite_data M (matrix_row_equiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((valuation_cover_of_finite_data M (matrix_row_equiv w M)).2 i k) ≤ 1 := by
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
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end is_polynomial_constraint
open is_polynomial_constraint

theorem polynomial_constraint_holds : is_polynomial_constraint := by
  intro h_arg_12522 h_arg_9445 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨h_loc_11874, h_loc_17422, -, huw, parabolic_lie_automorphism_exp_of_nilpotent_ad, bounded_field_representation_one⟩ := hfin w
  have h_mem_1062 := (hu false).1
  obtain ⟨h_loc_8965, horder⟩ := hC.2.1 (d.κ₁ w) h_loc_11874
    fun j => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.κ₁ w) j)
  replace h_loc_8965 : ch.shape (d.finite_place_index ch w) = d.κ₁ w := h_loc_8965
  replace horder : ch.order (d.finite_place_index ch w) =
      fun j : Fin (s + 1) => matrix_row_equiv w.1 (d.indexed_valuation_matrix ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (valuative_matrix (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    valuative_matrix_entry_bound h_mem_1062 huw h_loc_11874.2.2 fun h => (bounded_field_representation_one h).2
  have hM : ∀ (sec_103 : ℕ) l transfer_of_algebraic_independent_images, w (d.indexed_valuation_matrix ch (d.κ₁ w) sec_103 l transfer_of_algebraic_independent_images) ≤ 1 := by
    intro sec_103 l transfer_of_algebraic_independent_images
    simp only [NumberFieldBoundParameters.indexed_valuation_matrix, h_loc_17422, NumberFieldBoundParameters.bool_scalar, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (transfer_of_algebraic_independent_images : ℕ) < sec_103 ∧ (transfer_of_algebraic_independent_images : ℕ) < s
    · simpa [Matrix.mul_apply, NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hk] using (hMin.2.2.1 l ⟨transfer_of_algebraic_independent_images, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hk] using hΦ l (ch.π sec_103 transfer_of_algebraic_independent_images)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumberFieldBoundParameters.chart_matrix_pair, h_loc_8965, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact valuation_cover_entries_le_one h_arg_12522 h_arg_9445 (fun x y => w.add_le x y) (hM j₀)
  have h_loc_7991 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422] using huw
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422] using (parabolic_lie_automorphism_exp_of_nilpotent_ad l).1
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (parabolic_lie_automorphism_exp_of_nilpotent_ad l).2 using 2
    by_cases valuation_condition_of_analytic_hypotheses : (d.κ₁ w).kind = 2 <;>
      simp only [valuation_condition_of_analytic_hypotheses, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_mem_1062, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_loc_7991.1 _ _ | simp
  · simp only [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, h_loc_8965, h_loc_17422, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_loc_7991.1 _ _ | simp
  · simp [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point, NumberFieldBoundParameters.bool_scalar, h_loc_8965, h_loc_17422]
  · simpa [SplitIndexSystem.eval2_pderiv_sum_smul_map, NumberFieldBoundParameters.exists_bounded_multiplicities, NumberFieldBoundParameters.specialization_at_marked_point] using h_loc_7991.2 q.1 q.2

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

namespace has_nonsingular_point
variable {F : Type} [Field F]

theorem valuation_cover_diagonal_ne_zero (hD : absolute_value_comparison_1) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (valuation_cover_of_finite_data M τ).2 i i ≠ 0 := by
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · obtain ⟨Y, B, h_loc_22259⟩ := hD F ι n M τ h
    have hF : matrix_factorization_condition M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => matrix_factorization_condition M τ p.1 p.2)
      ⟨(Y, B), h_loc_22259⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_valuation_monomial_quotient (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (wed_100 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos wed_100).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem has_sum_fourfold_product {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_of_not_mem [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem div_add_le_div_of_mul_le {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem mul_sub_div_cancel {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end has_nonsingular_point

open has_nonsingular_point in
theorem exists_nonsingular_point : has_nonsingular_point := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, h_loc_19600, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, h_loc_23654⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_loc_14065.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.chart_matrix_pair ch f j).2 i i ≠ 0 := fun f i =>
    valuation_cover_diagonal_ne_zero hD _ _ i
  have h_le_4639 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.chart_matrix_pair ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have eval_weighted_homogeneous_smul_1 : (0 : ℕ) < d.eval_weighted_homogeneous_scale := Nat.ceil_pos.2 (Real.exp_pos _)
  have wed_100 : ∀ a, d.bool_scalar a ≠ 0 := by
    intro a
    cases a
    · simp [NumberFieldBoundParameters.bool_scalar]
    · simp [NumberFieldBoundParameters.bool_scalar, eval_weighted_homogeneous_smul_1.ne']
  have exh_100 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.specialization_at_marked_point ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.chart_matrix_pair ch f j).2 i i)) -
        ((ch.shape f).coordinate_pow_mem_of_homogeneous_system d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.exists_joint_modular_model j * Real.log (w (d.bool_scalar (ch.shape f).real))) := by
    intro w f
    have h1 := log_valuation_monomial_quotient w hX (h_le_4639 f) (hu (ch.shape f).real).1 (wed_100 (ch.shape f).real) d.D
      (d.T - 2 * d.local_derivation_defect j - 1) ((ch.shape f).coordinate_pow_mem_of_homogeneous_system d.D d.W) (d.exists_joint_modular_model j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.chart_matrix_pair ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.chart_matrix_pair ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_loc_2389 : ∀ v, ch.shape (d.infinite_place_label_1 ch v) = d.infinite_place_bounds_1 v := fun v =>
    (hC.2.1 (d.infinite_place_bounds_1 v) (hinf v).1 _).1
  have h_loc_3368 : ∀ w, ch.shape (d.finite_place_index ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_loc_23560 : ∀ v : InfinitePlace F,
      Real.log (v ((d.specialization_at_marked_point ch e).β (some j) (d.infinite_place_label_1 ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch v) j).2 i i)) -
          ((d.infinite_place_bounds_1 v).coordinate_pow_mem_of_homogeneous_system d.D d.W * Real.log (v (d.u true)) + d.exists_joint_modular_model j * -d.absolute_value_constant) := by
    intro v
    have h1 := exh_100 v.1 (d.infinite_place_label_1 ch v)
    have h2 : v.1 (d.bool_scalar true) = ((d.eval_weighted_homogeneous_scale : ℕ) : ℝ)⁻¹ := by
      simp only [NumberFieldBoundParameters.bool_scalar, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.eval_weighted_homogeneous_scale)
    rw [h_loc_2389 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_loc_16702 : ∀ w : FinitePlace F,
      Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) -
          (d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := exh_100 w.1 (d.finite_place_index ch w)
    have h2 : w.1 (d.bool_scalar false) = 1 := by simp [NumberFieldBoundParameters.bool_scalar]
    rw [h_loc_3368 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_loc_16121 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.chart_matrix_pair ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_loc_16121.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have h_le_169 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_loc_16121.mem_toFinset.2 hw)))
  have hle_123 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.chart_matrix_pair ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_loc_22257 : ∀ w ∉ S, (((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_of_not_mem (hle_123 _ i) hw
  have h_loc_12545 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))) =
      ∑ w ∈ T, Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_1890 => hw ?_
    beta_reduce
    rw [h_loc_16702 w, log_eq_zero_of_not_mem h_le_169 h_mem_1890, hGf w h_mem_1890,
      h_loc_22257 w fun h => h_mem_1890 (hST h)]
    ring
  have h_loc_21584 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_1890 => hw (hGf w h_mem_1890)
  have decode_assignment := has_sum_fourfold_product Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.specialization_at_marked_point ch e).β (some j) (d.infinite_place_label_1 ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infinite_place_bounds_1 v).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) (d.exists_joint_modular_model j * d.absolute_value_constant)
    (fun v _ => by rw [h_loc_23560 v]; ring)
  have E2 := has_sum_fourfold_product T
    (fun w : FinitePlace F => Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_loc_16702 w]; ring)
  have residue_observable_transform : ∑ w ∈ T, ((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ h_loc_23872 => by rw [h_loc_22257 w h_loc_23872, zero_mul]).symm
  have indexed_polynomial_row : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_le_169, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have finitary_prime_condition : d.local_exponent_sum_sub_correction ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i))) := by
    rw [NumberFieldBoundParameters.local_exponent_sum_sub_correction, h_loc_21584]
  have integral_polynomial_hypothesis : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hlo_118 : 0 ≤ radical_map_maximal_ideal_of_reduced_fibers d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : radical_map_maximal_ideal_of_reduced_fibers d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : radical_map_maximal_ideal_of_reduced_fibers d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infinite_place_bounds_1 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_loc_19600 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have h_loc_4271 := div_add_le_div_of_mul_le hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_loc_15008 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (radical_map_maximal_ideal_of_reduced_fibers d S / finrank ℚ F)
    (d.local_exponent_sum_sub_correction ch j / finrank ℚ F) hlo_118 hR1 (by linarith [h_loc_4271])
  have h_loc_7836 := mul_le_mul_of_nonneg_left h_loc_15008 hd.le
  rw [mul_sub_div_cancel hd.ne'] at h_loc_7836
  have matrix_geometry_eq := congrArg (fun z : ℝ => (d.D : ℝ) * z) indexed_polynomial_row
  have polynomial_relations := congrArg (fun z : ℝ => ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) * z) finitary_prime_condition
  simp only [mul_add, mul_zero, mul_neg] at matrix_geometry_eq polynomial_relations
  rw [place_selection_height, h_loc_12545, decode_assignment, E2, residue_observable_transform, integral_polynomial_hypothesis]
  unfold radical_map_maximal_ideal_of_reduced_fibers at h_loc_7836
  linarith

end w_arith.FixedDegree_1

end
