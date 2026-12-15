module
public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.UpInjective_M45275
public import P.DistReductionZeroLeZero_M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMetricBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

private theorem dist_finset_sum_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem large_scale_family_bound {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_le_3439 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : indexed_polynomial_family_parameter_condition)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, Inv_100 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_mem_2232 : D ≤ S) (h : ∀ α, cartier_image_condition (F α) R D o) :
    cartier_image_condition (Inv_100.wei_100 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_loc_15161 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α =>
    ((joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_loc_15161 α)
  choose u hu hdu using h'
  obtain ⟨v, wed_100, h_loc_17015, -⟩ := simultaneous_rational_approximation w.exists_bihomogeneous_coordinates ω hS h_le_3439 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_mem_2232) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at wed_100 h_loc_17015
  refine ⟨v, wed_100, ?_⟩
  have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_finset_sum_le _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_loc_16003 := dist_triangle v (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem large_scale_bounds {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (h_le_5827 : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_20272 : T ^ 3 = T * T ^ 2 := by ring
  have h_loc_21473 : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have hle_120 : T ≤ G := by linarith [pow_two_nonneg T]
  have h_le_8854 : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have h_le_5658 : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_loc_1120 : (0 : ℝ) < G ^ 2 := by positivity
  have prime_bound_le : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have h_le_337 : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ h_loc_1120.ne'
  have h_loc_11358 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ continuous_matrix_eq
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_loc_11358
  have h_le_7436 : G ^ 2 = G * G := by ring
  have h_le_4108 : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one _)
  have h_le_7296 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith)
  have h_loc_3903 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos adj_101).trans (by linarith)
  have h_le_4235 : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have h_le_15 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have h_le_8396 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul adj_101.ne' h_loc_1120.ne', Real.log_pow]; push_cast; linarith
  have h_le_8676 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have h_le_6811 : m * G ≤ T * G := mul_le_mul_of_nonneg_right h_le_4108 hne_106.le
  have h_le_142 : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le pol_110 continuous_matrix_eq
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have spe_100 : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have finite_prime_condition_of_max_valuation_diff : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul polynomial_relation_iff h_le_5658 hne_106.le (by positivity)
    have integral_polynomial_hypothesis_of_aux_conditions : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_loc_7992 : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have h_le_4717 : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have integral_extension_eq : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_5651 : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have abv_100 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at abv_100 ⊢; linarith
    linarith
  have h_loc_15062 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left h_le_4235 (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have h_le_7145 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_4985 : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h_loc_21996 : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have map_ring_bifiltration_exp_mul_exp : T ≤ T ^ 2 * G := le_trans polynomial_relation_iff (le_mul_of_one_le_right (by positivity) continuous_matrix_eq)
    have h_le_5460 : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have h_le_1653 : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have h_le_1050 : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right h_loc_21473 hne_106.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, h_le_7436]
    linarith
  have tangent_size_one_of_height_axioms : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_le_8854 hne_106.le
  have h_le_2547 : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have h_loc_7263 : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left h_le_2547 (inv_le_one_of_one_le₀ h_le_5827)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, h_loc_21996.trans h_le_1050, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) h_loc_7992 (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) h_loc_15062 (by positivity) (by linarith)
    have lift_compatibility_of_intertwining : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right hle_120 (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have polynomial_bound_of_joint_filtration : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have determinant_bounds_of_local_subgroups : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have level_subgroup_of_matrix_and_polynomial : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hle_120 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ h_le_5827).trans h_loc_11358
  ·
    have h_lt_505 : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have shifted_commutator_sandwich_eq_zero : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have mul_106 : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ h_le_5827)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) prime_bound_le.le
    have scaled_product_le_scaled_sq : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ adj_101]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, polynomial_relation_iff]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this prime_bound_le.le
        _ = 1 := by rw [mul_comm]; exact h_le_337
    have connected_invariant_open_comparison : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [shifted_commutator_sandwich_eq_zero]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have h_mem_2306 : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left prime_bound_le.le pol_110
      have eval_zero_combination_eq_sq : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have h_loc_14860 : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine connected_invariant_open_comparison.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have h_loc_8028 : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 hx
    rw [Real.rpow_add adj_101] at h_loc_8028
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have h_loc_10182 : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
    have h_loc_21959 : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub adj_101, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 adj_101.le

theorem exists_admissible_scale_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : AdmissibleScale Φ β r → ℕ → ℝ → ℝ≥0},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc Q (st x), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) → ∀ i : Fin 3,
    wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) Q' (Inv_100.wei_100 fun x => (ζ x).toInv_100)) (sc.G ^ 2) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_arg_10194 US zc δ δ₁ o e Λ Q Q' _ _ st h_loc_20711 h_le_8075 hQ ζ hζ i
  have env := h_le_8075.env
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with h_loc_7129
  set T := sc.T with h_arg_14208
  have matrix_submodule_eq : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.exists_small_power_specialization.1
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) env.cubic_splitting_bound
  have hle_120 : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ pol_110 (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_3732) _
      _ ≤ G := env.bound_eq_trans
  have continuous_matrix_eq : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ pol_110) hle_120
  have hne_106 : (0 : ℝ) < G := by linarith
  have h_le_4239 : (10 : ℝ) ^ 18 ≤ G := by
    have abv_100 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) matrix_submodule_eq 3
    norm_num at abv_100 ⊢
    linarith
  have h_cont_85 : G ^ 3000 ≤ sc.ω.Λ := env.power_bound
  have h_le_4108 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.step_bound
  have hm0 : (0 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := Nat.cast_nonneg _
  have h_loc_22993 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one _
  have h_ne_zero_1056 := h_loc_20711.beta_condition
  have h_loc_1360 := h_loc_20711.beta_le_one_twentieth
  have h_le_6772 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_ne_zero_1056]; linarith
    linarith [h_le_8075.one_div_beta_le]
  have theta_pow_le_scale_1 : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.power_le_tensor_height]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_loc_20711.one_le_rank
  have h_le_4404 : 2 * (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (coordinates_of_weight_operator β r : ℝ) := by unfold coordinates_of_weight_operator; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_1056]; nlinarith
    linarith
  have h_loc_13847 : (coordinates_of_weight_operator β r : ℝ) ≤ T := le_trans h_le_8075.weight_coordinate_le_theta theta_pow_le_scale_1
  have h_loc_19504 : ((scale_threshold β r : ℝ≥0) : ℝ) = (coordinates_of_weight_operator β r : ℝ) + 2 * r := by simp [scale_threshold]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := large_scale_bounds (T := T) (G := G) (m := (Fintype.card (AdmissibleScale Φ β r) : ℝ))
    (ρ := ((scale_threshold β r : ℝ≥0) : ℝ)) (a := (coordinates_of_weight_operator β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) matrix_submodule_eq hle_120 hm0 h_le_4108
    (by rw [h_loc_19504]; linarith) (by rw [h_loc_19504]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le, differential_generating_system_seven, differential_generating_system_2, differential_generating_system, differential_generating_system_1⟩ := key
  have differential_eq : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_le_5961 : G ≤ G ^ 16 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_loc_1120 : (0 : ℝ) < G ^ 2 := by positivity
  have h_loc_4634 : SeparatedScaleBounds (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { bound_refl := by linarith
      power_lower_bound := by  linarith only [h_le_4239, differential_eq]
      scale_condition_eq := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      log_identity := le_of_eq (by rw [← pow_mul])
      inv_scale_le := by rw [one_div]
      inv_le_one_1 := inv_le_one_of_one_le₀ (one_le_pow₀ continuous_matrix_eq)
      exists_bounded_degree_coefficients := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_cont_85⟩ }
  have hcell : ∀ x, cartier_image_condition (ζ x).toInv_100 G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := large_scale_family_bound (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)))
    h_loc_4634.inv_le_one_1 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_cont_85)
    (by linarith [le_trans (le_self_pow₀ pol_110 (by norm_num : (3 : ℕ) ≠ 0)) hle_120]) h_le_5961 h_le_5961 hcell
  have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (h_le_4108.trans h_loc_22993) hQ (Real.log_natCast_nonneg Q) adj_101.le
    nlinarith
  have h2 := cartier_image_smul h_loc_4634 (scale_threshold β r : ℝ≥0) shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection hpi
  have h3 := complex_period_condition.finite_weight_family_estimate (q' := fun _ : AdmissibleScale Φ β r => Q') h_loc_4634 (some (projective_residue_finset i)) (2 * r : ℝ≥0) scaled_product_le_scaled_sq
    (σ := T) pol_110 connected_invariant_open_comparison hH (card_orthogonal_set_le.trans (by linarith)) differential_generating_system_seven h2
  have h4 := cartier_image_smul h_loc_4634 ((scale_threshold β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact differential_generating_system_2) (card_orthogonal_set_le.trans (by linarith)) differential_generating_system_seven h3
  unfold change_box_modulus
  refine ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.witt_bound_of_cartier_image (cartier_image_condition_mono h4 (by rw [NNReal.coe_inv]; exact differential_generating_system) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact differential_generating_system_1

end ExtendedRiemannHypothesis_1.FiniteMetricBounds
