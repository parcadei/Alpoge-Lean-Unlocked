module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.MatrixBoundsOfEntrywiseApprox_M44548
public import P.SubmoduleLeOfPrimeScale_M54925
public import P.DistLeOfRareResidueError_M98863
public import P.ChoosePeriodicModPrimePower_M49038
public import P.TransformSubmoduleBot_M50951

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasure_20
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

theorem bounded_filtration_coefficients {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.local_approximation_bound p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      MatrixNormScaling (N.fif_100 fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i (dis_103 p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨ValuationPullbackBounds, h_loc_1261⟩ : ∃ ValuationPullbackBounds : ℝ, ValuationPullbackBounds = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have h_le_7629 : 0 < ValuationPullbackBounds := by rw [h_loc_1261]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = ValuationPullbackBounds := ⟨⟨ValuationPullbackBounds, h_le_7629.le⟩, rfl⟩
  have analytic_geometry : 0 < C := NNReal.coe_pos.mp (hC ▸ h_le_7629)
  refine ⟨C, analytic_geometry, fun j i => ?_⟩
  have exists_square_parameter_configuration : ∀ a, (C⁻¹ • y).step a = y.step (ValuationPullbackBounds * a) := by
    intro a
    rw [Mri_100.smul_step_bounds (inv_ne_zero analytic_geometry.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have h_loc_21592 : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold MatrixNormScaling
  intro a
  rw [exists_square_parameter_configuration, exists_square_parameter_configuration]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.fif_100 fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) 0 (dis_103 p j a)) = 1 := by
      rw [show (fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) 0 (dis_103 p j a)) =
          fun a => (((1 : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p)) ^ dis_103 p j a from funext fun a => by simp [integer_indexed_coefficients]]
      exact N.wei_117 p j
    rw [hφ, int_102.Sub.transform_submodule_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have val_151 : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have h_le_1623 : j = D + k := by omega
    have hper : EquivariantAnalyticProjection p D fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i (dis_103 p j a) := by
      intro b
      have hfl : dis_103 p j (b + 1 / (p : ℝ) ^ D) = dis_103 p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold dis_103
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [h_le_1623, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold integer_indexed_coefficients
      have h := MatrixSubmodules_1.choose_add_prime_pow (padic_matrix_set_transform p) p (-1 * (dis_103 p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (dis_103 p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * dis_103 p j b + -1 by ring] at h
      exact h.symm
    have h_gt_6 : Cou_100 fun a => integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) i (dis_103 p j a) :=
      (PrimeCharacteristicSequences.discretized_weight_measurable p j).map _
    have h_loc_20222 := hfp D (by omega) _ h_gt_6 hper (ValuationPullbackBounds * a)
    refine h_loc_20222.trans (y.anti ?_)
    have h_loc_22298 : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [h_le_1623, pow_add]
    have h_loc_19906 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [h_loc_22298]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ ValuationPullbackBounds * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have nor_101 : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ ValuationPullbackBounds := by rw [h_loc_1261]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have mul_vec_mem_kernel : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ ValuationPullbackBounds * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 h_loc_21592.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have h_loc_15676 : 2 * A < ValuationPullbackBounds * (i / (p : ℝ) ^ j) := by
      have h_loc_22298 : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ h_loc_22298 h_loc_21592]
        linarith
      have h_le_745 : ValuationPullbackBounds / (p : ℝ) ^ D₀ ≤ ValuationPullbackBounds * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq h_le_7629.le
      have hCA : 2 * A < ValuationPullbackBounds / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ h_loc_22298, h_loc_1261, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA h_loc_22298.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) h_loc_22298.le) (by linarith)
        have spe_100 : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases hei_109 : ValuationPullbackBounds * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ hei_109]
      exact le_top
    · have height_linear_forms_le : A < ValuationPullbackBounds * a := by nlinarith
      rw [hbot _ height_linear_forms_le, int_102.Sub.transform_submodule_bot]
      exact bot_le

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasure_20
