module

public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.CoordinateWeightLeAddOne_M70341
public import P.UpInjective_M45275
public import P.DistReductionZeroLeZero_M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData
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

theorem finite_measure_scale_estimate : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.InvariantPairApproximation sc Q (st α), ∀ i : Fin 3,
    wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) Q' (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
      (sc.G ^ 2) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  obtain ⟨C, analytic_geometry, hC⟩ := box_compatibility_estimate
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_arg_10194 US zc Q Q' _ _ st h_loc_20711 h_le_8075 hQ hQ' J i
  have env := h_le_8075.env
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_ne_zero_1056 := h_loc_20711.beta_condition
  have h_loc_1360 := h_loc_20711.beta_le_one_twentieth
  have h_le_6772 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_ne_zero_1056]; linarith
    linarith [h_le_8075.one_div_beta_le]
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.power_le_tensor_height]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have h_loc_18083 : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) h_loc_22210 _)
    have h_loc_102 : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have continuous_matrix_eq_2 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [h_loc_18083, h_loc_102, hN1]
    have h' := mul_le_mul_of_nonneg_left this continuous_matrix_eq_2
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ pol_110
  have h_le_3732 : 1 ≤ h := le_trans hP1 env.cubic_splitting_bound
  have h_loc_7162 : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_3732) _).trans env.bound_eq_trans
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hne_106 : (0 : ℝ) < sc.G := by linarith
  have integral_finset : (0 : ℝ) ≤ C := analytic_geometry.le
  have continuous_matrix_eq_2 : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ pol_110
  have h_le_4239 : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) continuous_matrix_eq_2
    linarith only [this, hPc, h_loc_7162]
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_4108 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (AdmissibleScale Φ β r) := by
      simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.step_bound]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_loc_20711.one_le_rank
  have h_le_4404 : 2 * (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (coordinates_of_weight_operator β r : ℝ) := by unfold coordinates_of_weight_operator; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_1056]; nlinarith
    linarith
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by simp [scale_threshold]
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [hρ]; linarith
  have h_le_2761 : (scale_threshold β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [h_le_8075.weight_coordinate_le_theta]
  have h_loc_23409 : (coordinates_of_weight_operator β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [h_le_8075.weight_coordinate_le_theta]
  have h_lt_51 : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]
  have coordinate_height_bound_one : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have h_loc_16434 : max US 1 ≤ sc.T := max_le (h_le_8075.small_scale_le.trans h_loc_22993) pol_110
  have differential_eq : sc.G ≤ sc.G ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_le_5961 : sc.G ≤ sc.G ^ 16 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_cont_85 : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.power_bound
  have h_loc_4634 : SeparatedScaleBounds (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { bound_refl := by linarith
      power_lower_bound := by  linarith only [h_le_4239, differential_eq]
      scale_condition_eq := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      log_identity := le_of_eq (by rw [← pow_mul])
      inv_scale_le := by rw [one_div]
      inv_le_one_1 := inv_le_one_of_one_le₀ (one_le_pow₀ continuous_matrix_eq)
      exists_bounded_degree_coefficients := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_cont_85⟩ }
  have blo_104 : ∀ α, cartier_image_condition ((J α).toEquivariantApproximation.toInv_100) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := large_scale_family_bound (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)))
    h_loc_4634.inv_le_one_1 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_cont_85)
    (by linarith) h_le_5961 h_le_5961 blo_104
  have coefficient_norm_4 : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hne_106]
  have h_mem_1849 : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have h_loc_19313 : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hne_106]
  have h_le_3408 : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul h_le_4108 h_loc_16434 (by linarith) adj_101.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, pol_110]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have h_le_1978 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by
    have h1 : (coordinates_of_weight_operator β r : ℝ) + 1 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2 := by nlinarith only [h_lt_51]
    calc Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) ≤ Real.sqrt (((coordinates_of_weight_operator β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (coordinates_of_weight_operator β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have h_loc_24528 : 0 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := Real.sqrt_nonneg _
  have prime_bound_le : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := h_loc_4634.inv_le_one_1
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have h_le_4717 : 2 ≤ sc.T * sc.G := by nlinarith only [h_loc_22210, continuous_matrix_eq]
  have h_le_5904 : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [h_le_4717]
  have h_le_411 : 0 ≤ C * sc.T ^ 5 := mul_nonneg integral_finset (by positivity)
  have combine_arithmetic_bounds : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_le_4108 hne_106.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq coefficient_norm_4 h_mem_1849 (by linarith)
    linarith only [h1, h2, hδ1, h_le_4717]
  have h_loc_2407 : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have h_lt_382 : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ pol_110 (by norm_num)
    linarith only [hPc, h_loc_7162, mul_le_mul_of_nonneg_left this integral_finset, h_le_411, continuous_matrix_eq_2]
  have h_loc_19073 : C * scale_threshold β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (coordinates_of_weight_operator β r + 1) ≤ sc.G ^ 2 := by
    calc C * scale_threshold β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (coordinates_of_weight_operator β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have h_le_7042 : (scale_threshold β r : ℝ) * (coordinates_of_weight_operator β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_le_4108 hne_106.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, h_le_4717]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, h_le_5904, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have h_le_4985 : sc.G ≤ sc.G ^ 14 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    calc (scale_threshold β r : ℝ) * (coordinates_of_weight_operator β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, h_loc_7162, h_le_4985, h_le_411, continuous_matrix_eq_2]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have h_loc_1720 := hC (q := Q) (q' := Q') (y := Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (S₁ := sc.G ^ 2)
    (z := max US 1) h_loc_20711 h_loc_4634 hpi hQz coordinate_height_bound_one h_loc_19073 h_le_7042 i
  have h_le_6141 : C * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.linear_count_le_log_cube
    have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
    have h_ne_zero_792 : 0 ≤ P⁻¹ := by positivity
    have h_loc_18133 : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have h_le_4311 : δ ≤ P⁻¹ := inv_anti₀ hP0 (h_loc_7162.trans differential_eq)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul h_le_4108 he he0 adj_101.le
    have h2 : Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans h_loc_23409)
        (by linarith only [h1, h_le_4311, le_mul_of_one_le_left h_ne_zero_792 pol_110]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ pol_110
      have : Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, h_le_4311, le_mul_of_one_le_left h_ne_zero_792 polynomial_relation_iff]
      have h' := mul_le_mul_of_nonneg_left this integral_finset
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ adj_101]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ pol_110 (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this integral_finset, h_le_411, continuous_matrix_eq_2]
      linarith only [mul_le_mul_of_nonneg_right h5 h_ne_zero_792, h_loc_18133]
    have abv_100 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (coordinates_of_weight_operator β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ h_loc_19073
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (coordinates_of_weight_operator β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left h_le_5827 this]
  exact ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.witt_bound_of_cartier_image (cartier_image_condition_mono h_loc_1720 hR' le_rfl h_le_6141)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2
