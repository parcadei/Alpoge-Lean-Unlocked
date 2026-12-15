module

public import P.AevalMapSubring_M08949

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.IntegralArithmetic

open com_125 com_125.Field.Quantitative_1 Real

section DifferentialCoordinateSystem

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def group_translate (f : G → ℝ → ℝ) (h_lt_532 : G) : G → ℝ → ℝ :=
  fun τ u => if τ = h_lt_532 then f h_lt_532 u else 0

theorem bounded_sum_translate {f : G → ℝ → ℝ} (hf : SublatticeShiftAndTailConditions f) (h_lt_532 : G) : SublatticeShiftAndTailConditions (group_translate f h_lt_532) := by
  intro τ
  by_cases h : τ = h_lt_532
  · have e : group_translate f h_lt_532 τ = f h_lt_532 := by funext u; simp [group_translate, h]
    rw [e]; exact hf h_lt_532
  · have e : group_translate f h_lt_532 τ = fun _ => 0 := by funext u; simp [group_translate, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem paired_integral_error_bounds {f : G → ℝ → ℝ} (hf : SublatticeShiftAndTailConditions f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |interval_log_integral T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |paired_integrals_eq_diagonal T f| ≤ Fintype.card G * (n * w) := by
  have form_nonneg_of_mem : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ h_lt_532 : G, |∫ u in (0 : ℝ)..T, f h_lt_532 u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f h_lt_532 u| ≤ n * w := by
    intro h_lt_532
    obtain ⟨h1, h2⟩ := abs_interval_log_integral_le (T := T) (bounded_sum_translate hf h_lt_532) hw
      (fun τ u => by
        by_cases h : τ = h_lt_532
        · rw [show group_translate f h_lt_532 τ u = f h_lt_532 u by simp [group_translate, h]]; exact hn h_lt_532 u
        · rw [show group_translate f h_lt_532 τ u = 0 by simp [group_translate, h], abs_zero]; exact form_nonneg_of_mem)
      h_lt_532 (fun τ h u => by simp [group_translate, h])
      (fun u hu => hs h_lt_532 u (by simpa [group_translate] using hu))
    have e1 : interval_log_integral T (group_translate f h_lt_532) = ∫ u in (0 : ℝ)..T, f h_lt_532 u * rexp (-u) := by
      rw [interval_log_integral, Finset.sum_eq_single h_lt_532 (fun τ _ h => by simp [group_translate, h]) (by simp)]
      simp [group_translate]
    have e2 : paired_integrals_eq_diagonal T (group_translate f h_lt_532) = ∫ u in (0 : ℝ)..T, f h_lt_532 u := by
      rw [paired_integrals_eq_diagonal, Finset.sum_eq_single h_lt_532 (fun τ _ h => by simp [group_translate, h]) (by simp)]
      simp [group_translate]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |interval_log_integral T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h_arg_5252 : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |paired_integrals_eq_diagonal T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h_arg_5252 : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_eq_card_sq_mul_integral (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, SublatticeShiftAndTailConditions (X i u)) :
    ∑ norm_bound_operator_action : F × F, interval_log_integral T (paired_integrand e X norm_bound_operator_action) =
      (Fintype.card F : ℝ) ^ 2 * interval_log_integral T (∑ i, marginal_observable (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ norm_bound_operator_action : F × F, interval_log_integral T (X i (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2)) =
      Fintype.card F * ∑ u, interval_log_integral T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, interval_log_integral T (X i (a * e i + b)) = ∑ u, interval_log_integral T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => interval_log_integral T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, SublatticeShiftAndTailConditions (marginal_observable (X i)) := fun i =>
    SublatticeShiftAndTailConditions.smul _ (bounded_sum_absolute_value_sum _ _ fun u _ => hX i u)
  have rhs : interval_log_integral T (∑ i, marginal_observable (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, interval_log_integral T (X i u) := by
    rw [interval_log_integral_sum T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [marginal_observable, interval_log_integral_smul, interval_log_integral_sum T _ _ fun u _ => hX i u]
  calc ∑ norm_bound_operator_action : F × F, interval_log_integral T (paired_integrand e X norm_bound_operator_action)
      = ∑ norm_bound_operator_action : F × F, ∑ i, interval_log_integral T (X i (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2)) :=
        Finset.sum_congr rfl fun norm_bound_operator_action _ => interval_log_integral_sum T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ norm_bound_operator_action : F × F, interval_log_integral T (X i (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, interval_log_integral T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem sum_eq_card_sq_mul_average (Φ : F × F → ℝ) :
    ∑ norm_bound_operator_action, Φ norm_bound_operator_action = (Fintype.card F : ℝ) ^ 2 * pair_integral Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pair_integral, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end DifferentialCoordinateSystem

section number_field_zeta_condition

theorem coefficient_zero_above_threshold {h_loc_4083 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_loc_4083 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (aeval_map_subring h_loc_4083 f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((h_loc_4083 : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [aeval_map_subring, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ h_loc_4083 := by exact_mod_cast (by omega : j + 1 ≤ h_loc_4083)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem measurable_extrapolation_bound {h_loc_4083 m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_loc_4083 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (distance_sq_extrapolation_bound η (fun j => (aeval_map_subring h_loc_4083 f j : ℝ)) s) ∧
      (∀ u, |distance_sq_extrapolation_bound η (fun j => (aeval_map_subring h_loc_4083 f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ distance_sq_extrapolation_bound η (fun j => (aeval_map_subring h_loc_4083 f j : ℝ)) s u) ∧
      ∀ u, distance_sq_extrapolation_bound η (fun j => (aeval_map_subring h_loc_4083 f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨measurable_distance_extrapolation _ _ _, fun u => abs_extrapolation_le_sum (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => mem_window_of_weight_ne_zero hη (fun j hj => coefficient_zero_above_threshold hη hβ hf j hj) hu⟩
  · show |(aeval_map_subring h_loc_4083 f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((h_loc_4083 : ℤ) - 1 - j)
  · unfold distance_sq_extrapolation_bound
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem exp_weighted_index_bound {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s h_loc_4083 m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + h_loc_4083 ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < h_loc_4083) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - h_loc_4083 : ℤ) : ℝ) * η) * RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation d) η m 0 h_loc_4083 =
      x * ∫ u in (0 : ℝ)..Real.log x, distance_sq_extrapolation_bound η (fun j => (aeval_map_subring h_loc_4083 d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := refined_weight_eq_scaled_integral hx hη hK (s := s) (m := m) (ψ := aeval_map_subring h_loc_4083 d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((h_loc_4083 : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : integer_index_bound_3 K s (aeval_map_subring h_loc_4083 d) = fun i => d (i - ((K : ℤ) - s - h_loc_4083)) :=
    integer_index_reverse_shift K s h_loc_4083 d hd hs
  rw [h2]
  show _ = RootEnumerationCertificate.wt (fun j k => RootEnumerationCertificate.exists_refined_invariant_approximation d j (k - ((K : ℤ) - s - h_loc_4083))) η m 0 K
  rw [certificate_weight_independent_of_bounds (fun j k => RootEnumerationCertificate.exists_refined_invariant_approximation d j (k - ((K : ℤ) - s - h_loc_4083))) η m
    (k₀' := 0 + ((K : ℤ) - s - h_loc_4083)) (k₁' := (h_loc_4083 : ℤ) + ((K : ℤ) - s - h_loc_4083)) (fun j k hjk => ?_),
    shifted_presentation_weight_bound]
  have has_matrix_derivative_at_ratio : d (k - ((K : ℤ) - s - h_loc_4083)) ≠ 0 := by
    intro h0
    apply hjk
    simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h0]
  obtain ⟨h3, h4⟩ := hd _ has_matrix_derivative_at_ratio
  constructor <;> constructor <;> omega

end number_field_zeta_condition

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem exponent_support_bound (D : IndexedGrowthParameters F) {h_loc_4083 : ℕ}
    (h_le_161 : ∀ n t k, D.g n t k ≤ n) (h_arg_54 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.is_admissible_complex_vector n) ⊕ Fin (D.Int_101 n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, extend_galois_weights L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, extend_galois_weights L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083 := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : extend_galois_weights L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [extend_galois_weights, h]
      rw [e]; exact ⟨h_le_161 n t, hg n t⟩
    · have e : extend_galois_weights L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [extend_galois_weights, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨h_arg_54 n t _, hg' n t _⟩

open Classical in
theorem galois_exponent_apply (D : IndexedGrowthParameters F) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (h_loc_4083 : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    galois_exponent_profile L D num scaled_pair_sum h_loc_4083 ⟨k, a, r, ν⟩ τ' =
      aeval_map_subring h_loc_4083 (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = scaled_pair_sum k
    · simp [galois_exponent_profile, extend_galois_weights, aeval_map_subring, h]
    · simp [galois_exponent_profile, extend_galois_weights, aeval_map_subring, h]
  · rfl

theorem indexed_growth_integral_bound (D : IndexedGrowthParameters F) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {h_loc_4083 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_loc_4083 : ℝ) * η ≤ β₀)
    (h_le_161 : ∀ n t k, D.g n t k ≤ n) (h_arg_54 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (n : growth_parameter_space D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := exponent_support_bound L D h_le_161 h_arg_54 hg hg' (num k) (scaled_pair_sum k) ν τ
  rw [galois_exponent_apply]
  exact measurable_extrapolation_bound hη hβ hsupp hle (start k)

theorem indexed_growth_sum_bound (D : IndexedGrowthParameters F) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {h_loc_4083 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_loc_4083 : ℝ) * η ≤ β₀)
    (h_le_161 : ∀ n t k, D.g n t k ≤ n) (h_arg_54 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (n : growth_parameter_space D num) :
    SublatticeShiftAndTailConditions (fun τ u => distance_sq_extrapolation_bound η (fun j => (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := indexed_growth_integral_bound L D num scaled_pair_sum start hη hβ h_le_161 h_arg_54 hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem sum_galois_weight_integrals {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (eval_sum_elim_eq_algebra_map_mul : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, SublatticeShiftAndTailConditions (fun τ u => distance_sq_extrapolation_bound η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, interval_log_integral T (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) =
      ∑ n, interval_log_integral T (fun τ u => distance_sq_extrapolation_bound η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, interval_log_integral T (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => eval_sum_elim_eq_algebra_map_mul n = b),
          interval_log_integral T (fun τ u => distance_sq_extrapolation_bound η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← interval_log_integral_sum T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [galois_weight_function_1, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem exponent_profile_bound (D : IndexedGrowthParameters F) (e : ι → F) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {h_loc_4083 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_loc_4083 : ℝ) * η ≤ β₀)
    (h_arg_54 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k))) :
    (0 ≤ T → 0 ≤ interval_log_integral T
        (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x))) ∧
      |interval_log_integral T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |paired_integrals_eq_diagonal T (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [affine_difference_galois_weight]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => measurable_extrapolation_bound hη hβ (hg' (num k) t (decide (τ = scaled_pair_sum k)))
    (h_arg_54 (num k) t (decide (τ = scaled_pair_sum k))) (start k)
  have hf : SublatticeShiftAndTailConditions (fun τ u => distance_sq_extrapolation_bound η
      (fun j => (aeval_map_subring h_loc_4083 (D.g' (num k) t (decide (τ = scaled_pair_sum k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := paired_integral_error_bounds (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem shifted_exponent_sum (D : IndexedGrowthParameters F) {h_loc_4083 : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (h_loc_4083 : ℝ) * η ≤ β₀) (h_le_161 : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, SublatticeShiftAndTailConditions (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start i u)) ∧
      (∀ u τ v, 0 ≤ localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start i u τ v) ∧
      ∑ u, interval_log_integral T (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start i u) *
          paired_integrals_eq_diagonal T (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start i u) ≤
        (D.is_admissible_complex_vector (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start i with h_loc_21112
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have h_loc_20420 : ∀ o : Option (Fin (D.is_admissible_complex_vector (num i))), (∀ j, |option_extend_zero (galois_coordinate_value D h_loc_4083 (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ option_extend_zero (galois_coordinate_value D h_loc_4083 (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → option_extend_zero (galois_coordinate_value D h_loc_4083 (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [option_extend_zero], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => coefficient_zero_above_threshold hη hβ (hg _ t) j hj⟩
      show |(aeval_map_subring h_loc_4083 (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_le_161 (num i) t ((h_loc_4083 : ℤ) - 1 - j)
  have hX : ∀ u, SublatticeShiftAndTailConditions (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [h_loc_21112]; unfold localized_weight_function
      split_ifs
      · exact measurable_distance_extrapolation _ _ _
      · exact measurable_const
    · rw [h_loc_21112]; unfold localized_weight_function
      split_ifs
      · exact abs_extrapolation_le_sum (Nat.cast_nonneg _) (h_loc_20420 _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [h_loc_21112]; unfold localized_weight_function
    split_ifs
    · unfold distance_sq_extrapolation_bound
      split_ifs
      · exact (h_loc_20420 _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by positivity
  have hP : ∀ u, interval_log_integral T (X u) * paired_integrals_eq_diagonal T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := abs_interval_log_integral_le (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [h_loc_21112]; unfold localized_weight_function
          split_ifs
          · exact abs_extrapolation_le_sum (Nat.cast_nonneg _) (h_loc_20420 _).1 _ _
          · simp)
        (scaled_pair_sum i) (fun τ hτ v => by rw [h_loc_21112]; simp [localized_weight_function, Ne.symm hτ])
        (fun v wed_100 => by
          rw [h_loc_21112] at wed_100; unfold localized_weight_function at wed_100
          split_ifs at wed_100
          · exact mem_window_of_weight_ne_zero hη (h_loc_20420 _).2.2 wed_100
          · exact absurd rfl wed_100)
      calc interval_log_integral T (X u) * paired_integrals_eq_diagonal T (X u) ≤ |interval_log_integral T (X u) * paired_integrals_eq_diagonal T (X u)| := le_abs_self _
        _ = |interval_log_integral T (X u)| * |paired_integrals_eq_diagonal T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [h_loc_21112]
        simp [localized_weight_function, IndexedGrowthParameters.ρ, hu, option_extend_zero, distance_sq_extrapolation_bound]
      simp [h0, interval_log_integral, paired_integrals_eq_diagonal]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.is_admissible_complex_vector (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, interval_log_integral T (X u) * paired_integrals_eq_diagonal T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) analytic_polynomial_condition_of_special_linear

end Field

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.IntegralArithmetic
