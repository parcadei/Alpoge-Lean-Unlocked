import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F] [Algebra F base_field] {v : AbsoluteValue base_field ℝ} {l : FinitePlace F}

theorem UniformSectionFrameBounds.valuation_le_iff_inv_mul_mem_comap (h : UniformSectionFrameBounds v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem UniformSectionFrameBounds.finite_place_le_one_of_mem (h : UniformSectionFrameBounds v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.valuation_le_iff_inv_mul_mem_comap a 1

theorem UniformSectionFrameBounds.valuation_comparison_of_uniformizer (h : UniformSectionFrameBounds v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.valuation_le_iff_inv_mul_mem_comap 1 a).not

theorem UniformSectionFrameBounds.lt_one_of_frame_bound (h : UniformSectionFrameBounds v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.valuation_comparison_of_uniformizer n).2 hn

theorem UniformSectionFrameBounds.nat_cast_eq_prime_pow_mul_unit (h : UniformSectionFrameBounds v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem nat_cast_le_one_of_nonarchimedean_1 (wed_100 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := wed_100.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F base_field]

theorem FinitePlaceParameters.coordinate_bound_pos_and_attained (P : FinitePlaceParameters F) (l : FinitePlace F) : 0 < sum_sq_norm_inner_matrix_mul_vec_eq l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem FinitePlaceParameters.localized_indicator_weight_sub_eq (P : FinitePlaceParameters F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem FinitePlaceParameters.valuation_prime_and_root_lt_one (P : FinitePlaceParameters F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.coordinate_bound_pos_and_attained l))

theorem FinitePlaceParameters.finite_place_prime_pos (P : FinitePlaceParameters F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem FinitePlaceParameters.bounded_interpolation_coordinate_bound (P : FinitePlaceParameters F) (l : FinitePlace F) : P.exists_integral_tuple_nonvanishing l = -sum_sq_norm_inner_matrix_mul_vec_eq l - Real.log (l (P.p l)) := by
  rw [FinitePlaceParameters.exists_integral_tuple_nonvanishing, map_div₀, Real.log_div (P.localized_indicator_weight_sub_eq l).ne' (P.finite_place_prime_pos l).ne', P.size, Real.log_exp]

theorem FinitePlaceParameters.finite_place_parameter_nonneg (P : FinitePlaceParameters F) (l : FinitePlace F) : 0 ≤ P.exists_integral_tuple_nonvanishing l := by
  rw [FinitePlaceParameters.exists_integral_tuple_nonvanishing, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.finite_place_prime_pos l)).2 (P.top l _ (P.lt l)))

end MarkedSubalgebraFamily

section DirectedValuationComplex

variable {K : Type} [Field K] [Algebra base_field K] {β : Valuation base_field ℝ≥0} {x : K} {c : base_field} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem measure_smul_1 (V : Val.EquivariantRadialContraction) (hρ : 0 < ρ) (h : PowerSeriesFrobeniusLift β x c ρ μ) (a : base_field) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly base_field β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra base_field K] in
theorem valuation_sum_mul_le {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra base_field K] in
theorem measure_sum_mul_lt {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem global_bound_of_local_bounds (V : Val.EquivariantRadialContraction) [IsCurveFunctionField base_field K] {X : Frame base_field K} {s : ℕ} {b : Fin s → base_field} (hb : PolynomialIdentityWitness X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : first_factor_relation_of_product (hom_100 β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [integral_and_residue_independent, hom_100, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.valuation_condition_5 base_field K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem i_sup_single_le_one (v : AbsoluteValue base_field ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → base_field) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end DirectedValuationComplex

theorem elimination_indices_mem {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ homogeneous_elimination_estimate n₀ n₁) : 2 ≤ w := by
  simp only [homogeneous_elimination_estimate, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
