module
public import P.LocalExponentSumSubCorrection_M52190
public import P.FiniteWeightedFiberBound_M01786
public import P.IndexedPresentationEstimate_M10356
public import P.IndexedPresentationEstimate_M11065
public import P.BalancedEstimateApply_M99927
public import P.FiniteBallConditionOfLe_M17259
public import P.RationalUltrascaleBounds_M08801

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

private theorem family_bound_component {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : nonnegative_function_family_bound n (bal_100 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold bal_100; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold bal_100; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold bal_100
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold bal_100; funext μ; simp [show ¬ m < j by omega]

theorem galois_measure_of_principle (h : galois_equivariant_approximation_condition) : galois_field_measure_condition := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg harnack_imaginary_part hq h_loc_17165
  have h_cont_126 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_loc_2689, h_le_4595⟩ := sc.rational_ultrascale_bounds
  have J : ∀ p : Fin g.K × Fin sc.n, w.EquivariantApproximation sc.ω q sc.n (bal_100 (p.2 + 1) (g.tendsto_centered_value_log p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (bounded_filtration_of_scale_interval hC (c₁ + 3) _ (by omega) h_cont_126 w sc g hW q hq h_loc_17165 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_loc_21112
  set R₀ := X ^ C with h_arg_3195
  set relation_witness_compatible := sc.T ^ c₁ with h_arg_11010
  have hX : relation_witness_compatible * sc.T ^ 3 = X := by rw [h_arg_11010, h_loc_21112, pow_add]
  have hme_102 : 1 ≤ relation_witness_compatible := one_le_pow₀ pol_110
  have hX1 : 1 ≤ X := one_le_pow₀ pol_110
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := cubic_radius_bounds hT hX hme_102 hR h_le_1699 hK0 hK form_nonneg_of_mem h_le_4595
  have h_loc_7910 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_arg_3195, h_loc_21112, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have h_mem_2083 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_1699) _
  have h_le_8613 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (by positivity)
  have h_le_6439 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_le_2560 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 form_nonneg_of_mem)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have h_le_1860 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_loc_24386 : 0 < X := by positivity
  have hle_124 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have h_loc_20888 : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (relation_witness_compatible⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [h_le_2560]
    refine le_trans (quadratic_radius_bounds hT hX hme_102 hR h_le_1699 hN1 hN2 (by positivity) h_le_1860 ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans h_le_8613 (le_trans h_le_6439 hΛ))
      rw [h_loc_7910]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := FlatUltrafilterModel.equivariant_approximation_family w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => bal_100 ((p.2 : ℕ) + 1) (g.tendsto_centered_value_log p.1)) cf J (inv_pos.2 h_loc_24386).le
    (fun p _ => family_bound_component p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (harnack_imaginary_part _ _)) hR
    (by positivity) (inv_pos.2 h_loc_24386) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl h_loc_20888
  have h_loc_24996 : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * bal_100 ((p.2 : ℕ) + 1) (g.tendsto_centered_value_log p.1) m μ) = a := by
    funext m μ
    rw [hg.sum_scale_differences ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_loc_24996 ▸ J₁
  have h_loc_7209 : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ h_mem_2083
    rw [h_loc_7910]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_mem_2368 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (relation_witness_compatible ^ 4 * sc.T ^ 4)⁻¹ := by rw [h_arg_11010, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ tan_101, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_loc_19448 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.exists_computable_growth_exponent P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_loc_19448 h_loc_7209 (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_le_1176 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.exists_computable_growth_exponent P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl form_nonneg_of_mem) sc.log_bound_eq
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_loc_21112, ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨finite_index_family_1, -⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w J₂ ha harnack_imaginary_part hτ1 hτ2 hq' hh
  have hk := inverse_power_error_le hT hme_102
  rw [← h_mem_2368] at hk
  rw [h_le_2560] at finite_index_family_1
  refine Exists.elim (FlatUltrafilterModel.EquivariantApproximation.mono w finite_index_family_1 (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_arg_12348 _ => ⟨h_arg_12348⟩
  · refine le_trans s1 ?_
    rw [h_loc_7910]
    have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg adj_101 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [h_loc_7910]
    have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.beta_condition.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have h_le_389 : 0 ≤ R₀ ^ 2 := by positivity
    have h_loc_24386 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg adj_101 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 h_le_389 hA) h3 h_loc_24386 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem exists_constant_of_galois_measure (h : galois_field_measure_condition) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → AdmissibleScale c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.InvariantPairApproximation sc q a) :=
  exists_measure_approximation_exponent h

end com_125
