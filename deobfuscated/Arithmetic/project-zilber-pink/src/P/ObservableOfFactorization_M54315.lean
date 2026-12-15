module
public import P.ExistsIterateCloseToConstant_M47972
public import P.ChangeModulus_M63690
public import P.DistResidueMapLe_M30227
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ResidueConditionAddSmul_M34394
public import P.FiltrationEstimateOfIndep_M65340
public import P.UniformPrimeWeightEstimate_M61614
public import P.ReindexInvReindex_M06724

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem PrimeResidues_1.card_mul_gap_le {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ matrix_family_bilinear_form a (u k)) (hM : prime_power_fiber_scaling_finset_sum s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (isi_100 a ^ 2 + isi_100 M ^ 2) / 2 - matrix_family_bilinear_form a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, matrix_family_bilinear_form a (u k) := Finset.sum_le_sum hu
  have h2 := sum_bilinear_form_le a s u
  have h3 := pairing_box_add_of_opposite a (prime_power_fiber_scaling_finset_sum s u) v'
  rw [hM] at h3
  have h4 : matrix_family_bilinear_form a M ≤ (isi_100 a ^ 2 + isi_100 M ^ 2) / 2 := by
    have := dist_sq_eq_symm_integral a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem PrimeResidues_1.bounded_parameter_add_2 {Y : Type} [MulAction ↥residue_coordinate_space Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y] [IsIsometricSMul ↥residue_coordinate_space Y]
    [SMulCommClass ↥residue_coordinate_space ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {x y : Y} (hx : PrimeLocalAnalysis.bou_100 Z x)
    (hy : PrimeLocalAnalysis.bou_100 Z y) : PrimeLocalAnalysis.bou_100 Z (x ⊞₂ y) := fun g hg => by rw [smul_box_add, hx g hg, hy g hg]

theorem PrimeResidues_1.bounded_parameter_set_of_smul {Y : Type} [MulAction ↥residue_coordinate_space Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y] [IsIsometricSMul ↥residue_coordinate_space Y]
    [SMulCommClass ↥residue_coordinate_space ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {x : Y} (c : ℝ≥0) (hx : PrimeLocalAnalysis.bou_100 Z x) :
    PrimeLocalAnalysis.bou_100 Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem PrimeResidues_1.bounded_parameter_set_finset_sum_character {Y : Type} [MulAction ↥residue_coordinate_space Y] [MetricSpace Y] [MetricCone Y] [Had_100 Y] [IsIsometricSMul ↥residue_coordinate_space Y]
    [SMulCommClass ↥residue_coordinate_space ℝ≥0 Y] {Γ : Type} {Z : characteristic_locus → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, PrimeLocalAnalysis.bou_100 Z (u i)) : PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := fun g hg => by
  rw [smul_finset_sum_character_1]; congr 1; funext i; exact hu i g hg

theorem PrimeResidues_1.projection_sum_eq_zero_1 {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp [Mri_100.projection_eq_zero_of_galois]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, Mri_100.filtration_sum_projection, ih, hu, add_zero]

theorem PrimeResidues_1.observable_of_factorization {Γ Δ : Type} {Y : characteristic_locus → Δ} {Z : characteristic_locus → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : observable_relation Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem PrimeResidues_1.coordinate_length_scale_estimate {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T analytic_polynomial_condition_17 σ₀ base_change_morphism κ₁ κ₂ A B G F symmetric_shear_conjugation : ℝ}
    (Lv paired_coordinate_locus_1 h_arg_13799 : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (h_loc_334 : 0 ≤ analytic_polynomial_condition_17) (hLP : analytic_polynomial_condition_17 ≤ T) 
    (h_loc_24748 : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (h_ne_zero_819 : 0 ≤ σ₀)
    (h_le_170 : 0 ≤ base_change_morphism) (hS2 : ∀ α, paired_coordinate_locus_1 α ≤ 4 * T) (h_loc_8795 : ∀ α, h_arg_13799 α ≤ κ₂) (h_loc_24872 : ∀ α, |h_arg_13799 α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (paired_coordinate_locus_1 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_arg_13799 α + n * analytic_polynomial_condition_17))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (h_loc_3284 : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * base_change_morphism) * B + A * (√(Fintype.card σ : ℝ) * base_change_morphism))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * analytic_polynomial_condition_17 + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * analytic_polynomial_condition_17 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : symmetric_shear_conjugation ≤ G) :
    symmetric_shear_conjugation ≤ ∑ α, s α * (analytic_polynomial_condition_17 + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + base_change_morphism)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with h_loc_13171
  have analytic_geometry : 0 ≤ C := by positivity
  have adj_101 : 0 ≤ T := by linarith
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * analytic_polynomial_condition_17 + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * analytic_polynomial_condition_17 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (analytic_polynomial_condition_17 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (analytic_polynomial_condition_17 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (analytic_polynomial_condition_17 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have local_valuation_transfer_of_variable_family : ((n : ℝ) * (s α * (analytic_polynomial_condition_17 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((paired_coordinate_locus_1 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_arg_13799 α + n * analytic_polynomial_condition_17 + (n * analytic_polynomial_condition_17 + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * analytic_polynomial_condition_17 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - analytic_polynomial_condition_17) + 2 * (s α * analytic_polynomial_condition_17) + n * (κ₂ - h_arg_13799 α) + 2 * (n * s α * κ₁) + (2 * T - paired_coordinate_locus_1 α / 2) := by ring
    have p1 : 0 ≤ s α * analytic_polynomial_condition_17 := mul_nonneg (hs0 α) h_loc_334
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - h_arg_13799 α) := mul_nonneg form_nonneg_of_mem.le (sub_nonneg.mpr (h_loc_8795 α))
    have projection_eq_of_bracket_eq_zero : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg form_nonneg_of_mem.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * base_change_morphism) * B + A * (√C * base_change_morphism)) ≤ ∑ α, s α * (analytic_polynomial_condition_17 + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left form_nonneg_of_mem]
    have h : (n : ℝ) * (∑ α, s α * (analytic_polynomial_condition_17 + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (analytic_polynomial_condition_17 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have h_loc_241 : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt analytic_geometry, Real.sq_sqrt adj_101]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have local_valuation_transfer_of_variable_family : ((n : ℝ) + 3) ^ 2 * T - (paired_coordinate_locus_1 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_arg_13799 α + n * analytic_polynomial_condition_17) =
          (4 * T - paired_coordinate_locus_1 α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - h_arg_13799 α) + n * (T - analytic_polynomial_condition_17) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h_loc_24748 α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - h_arg_13799 α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (h_loc_24872 α)).2)
      have projection_eq_of_bracket_eq_zero : 0 ≤ (n : ℝ) * (T - analytic_polynomial_condition_17) := mul_nonneg form_nonneg_of_mem.le (sub_nonneg.mpr hLP)
      have transpose_mul_form_eq_form_mul : 0 ≤ (n : ℝ) * T := mul_nonneg form_nonneg_of_mem.le adj_101
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt adj_101]
  have prime_bound_le : 0 ≤ √C * (σ₀ + n * base_change_morphism) := by positivity
  have he : √C * (σ₀ + n * base_change_morphism) * B + A * (√C * base_change_morphism) ≤ C * (10 * n * T * (σ₀ + base_change_morphism)) := by
    have h1 : √C * (σ₀ + n * base_change_morphism) * B ≤ √C * (σ₀ + n * base_change_morphism) * (√C * √T) := by
      rw [← Real.sqrt_mul analytic_geometry]; exact mul_le_mul_of_nonneg_left hB prime_bound_le
    have h2 : A * (√C * base_change_morphism) ≤ (n + 3) * (√C * √T) * (√C * base_change_morphism) :=
      mul_le_mul_of_nonneg_right h_loc_241 (by positivity)
    calc √C * (σ₀ + n * base_change_morphism) * B + A * (√C * base_change_morphism)
        ≤ √C * (σ₀ + n * base_change_morphism) * (√C * √T) + (n + 3) * (√C * √T) * (√C * base_change_morphism) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * base_change_morphism) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * base_change_morphism) := by rw [Real.mul_self_sqrt analytic_geometry]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * base_change_morphism) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr analytic_geometry) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + base_change_morphism)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ analytic_geometry
        have bracket_quadratic_form_le : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg adj_101 h_ne_zero_819) (sub_nonneg.mpr hn1)
        have definable_formula_exists_arrays : 0 ≤ T * base_change_morphism * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg adj_101 h_le_170) (sub_nonneg.mpr hn1)
        have eva_104 : 0 ≤ T * σ₀ := mul_nonneg adj_101 h_ne_zero_819
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + base_change_morphism)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + base_change_morphism)) := by ring
  rw [hsplit]
  linarith

variable (w : FlatUltrafilterModel)

theorem factored_modulus_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω)
    (P : Nat.Primes) (is_term_sum : σ → ℝ≥0) (hsi : ∀ α, is_term_sum α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_loc_17262 : τ ≤ 1 / 4)
    (hnorm : ∀ α, isi_100 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : characteristic_locus → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (valuation_of_directional_difference (X α) (κ ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : characteristic_locus → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
    (h_loc_8795 : ∀ α, matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ≤ κ₂) :
    matrix_family_bilinear_form (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)))
             (prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition (w.A.res P)
               (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α)))) ≤
      ∑ α, (is_term_sum α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * exists_uniform_approximation_exponent (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨h_loc_20584, hXI⟩ := joint_iff_marginals_and_independence.mp hX
  obtain ⟨DifferentialHeightData, h_le_4685, h_loc_22594⟩ := exists_independent_subset_rank_bound (Fin n → σ → ZMod (P : ℕ)) hX.1
  have h_le_2645 : Indep (fun ω α => X α ω) DifferentialHeightData := h_loc_22594.symm
  have h_loc_8479 : siegel_uniformization_1 (exi_114 (fun ω α => X α ω) DifferentialHeightData) := uniform_pair_iff.mpr ⟨hX, h_le_4685, h_le_2645⟩
  have hK : ∃ a : prime_field_alg_closure P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (prime_field_alg_closure P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have h_le_85 : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have h_mem_2487 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ h_mem_2487
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [tangent_size_one_of_height_axioms α₀])) (hT α₀)
  have h_loc_24748 : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [h_le_85 α, hv1 α])) (hT α)
  have h_loc_334 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_le_3444 : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have h_le_6690 : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [tangent_size_one_of_height_axioms α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have adj_101 : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : characteristic_locus => ()) := (h_loc_20584 α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := entropy_le_log_card_of_loc (Γ := Unit) hLc
      simp at this; linarith)
    rw [valuation_matrix_const, bilinear_form_zero_right] at h; linarith
  have h_loc_20083 : ∀ α, Indep (X α) DifferentialHeightData := fun α => h_le_2645.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have h_ne_zero_819 : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((h_loc_20083 α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := entropy_le_log_card_of_loc (Γ := Unit) hLc
        simp at this; nlinarith [h_loc_334])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set IntegralMatrixLift : characteristic_locus → ∀ α, ZMod (q α) := fun ω α => X α ω with h_arg_1040
  set y := prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω) with h_arg_2900
  have h_subset_62 : Loc (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω) :=
    Loc.wei_100 fun α => (h_loc_20584 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have h_loc_1101 : PrimeLocalAnalysis.bou_100 IntegralMatrixLift y := by
    refine PrimeResidues_1.bounded_parameter_add_2 (PrimeResidues_1.bounded_parameter_set_finset_sum_character _ _ fun α => ?_) (PrimeResidues_1.bounded_parameter_set_of_smul _ ?_)
    · exact ((hS α).exists_base_coordinates_of_galois_stable_line (h_loc_20584 α)).mono (PrimeResidues_1.observable_of_factorization (fun x => x α) fun _ => rfl)
    · exact (bounded_parameter_set_of_loc h_subset_62).mono (PrimeResidues_1.observable_of_factorization (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have hV0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local h_subset_62)).1
    rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, PrimeResidues_1.projection_sum_eq_zero_1 w.A.toNormalizedMeasureAction _ _ fun α => hS0 α _ (h_loc_20584 α), hV0]
    simp
  set eval_sum_elim_eq_algebra_map_mul := PrimeResidues_1.modular_coordinate_transform w Ω v S X DifferentialHeightData with h_loc_11788
  have hreg : y ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction DifferentialHeightData = prime_power_fiber_scaling_finset_sum Finset.univ eval_sum_elim_eq_algebra_map_mul := PrimeResidues_1.filtration_estimate_of_indep w hq S hS hS0 h_loc_8479
  set ω := prime_power_fiber_scaling_finset_sum Finset.univ eval_sum_elim_eq_algebra_map_mul with h_arg_2217
  set v0 := prime_power_fiber_scaling_finset_sum Finset.univ fun α => is_term_sum α • witt_lift_matrix_condition (w.A.res P) (exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α)))
    with h_arg_14501
  set base_change_morphism := 2 * exists_uniform_approximation_exponent (2 * τ) T with h_le_170
  set C : ℝ := (Fintype.card σ : ℝ) with h_loc_13171
  set δ := √C * (σ₀ + n * base_change_morphism) with h_arg_13908
  have hγ : matrix_family_bilinear_form (w.A.map_105 P y) v0 ≤ matrix_family_bilinear_form (w.A.map_105 P ω) v0 := by
    have hr := residue_condition_add_smul_1 P h_loc_1101 hy0 h_le_2645 h_le_4685.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, matrix_family_pairing_comm (w.A.map_105 P y ⊞₂ _), matrix_family_pairing_comm (w.A.map_105 P y)]
    have h1 := pairing_box_add_of_opposite v0 (w.A.map_105 P y) (witt_lift_matrix_condition (w.A.res P) DifferentialHeightData)
    have h2 : 0 ≤ matrix_family_bilinear_form v0 (witt_lift_matrix_condition (w.A.res P) DifferentialHeightData) := by
      rw [matrix_family_pairing_comm]
      refine le_trans ?_ (sum_bilinear_form_le (witt_lift_matrix_condition (w.A.res P) DifferentialHeightData) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [matrix_family_bilinear_form_smul_right, (independent_sum_and_orthogonality (Z' := exi_114 (derivation_residue_set (P : ℕ) (exists_uniform_adjoint_residual_bound (X α))) (change_modulus_1 (Ω α) (v α) (X α))) (h_le_2645.symm.mono (fun _ _ h => h) (PrimeResidues_1.observable_of_factorization
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => independent_frame_estimate hX h_le_2645 k
  set u : Fin n → (w.A.res P).M.F := fun k => prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
    is_term_sum α • witt_lift_matrix_condition (w.A.res P) (exi_114 (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData (.inl (k, α))) (augmented_residue_family (P : ℕ) n Ω v X DifferentialHeightData (.inr α)))
    with h_arg_9824
  have homogeneous_component_mem_move : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    PrimeResidues_1.prime_power_auxiliary_estimate w hq S hS hS0 P h_loc_8479 hT hτ h_loc_17262 hshift k (g k) (hg k)
  have h_le_1818 : isi_100 v0 ≤ √(C * T) := PrimeResidues_1.uniform_prime_weight_estimate (w.A.res P) hK hq hX P is_term_sum hsi hT
  have h_le_5636 : ∀ k, dist (g k • v0) (u k) ≤ √C * base_change_morphism := fun k =>
    PrimeResidues_1.uniform_trace_family (w.A.res P) hK hq P h_loc_8479 is_term_sum hsi hT hτ h_loc_17262 k (g k) (hg k)
  have hgn : ∀ k, isi_100 (g k • v0) = isi_100 v0 := fun k => by
    have h := bilinear_form_smul_invariant_1 (g k) v0 v0
    rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).mp h
  have prime_bound_le : 0 ≤ δ := le_trans dist_nonneg (homogeneous_component_mem_move ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      matrix_family_bilinear_form (w.A.map_105 P ω) v0 - (δ * isi_100 v0 + isi_100 ω * (√C * base_change_morphism)) ≤ matrix_family_bilinear_form (w.A.map_105 P ω) (u k) := by
    intro k _
    have e1 : matrix_family_bilinear_form (w.A.map_105 P ω) v0 = matrix_family_bilinear_form (w.A.map_105 P (g k • ω)) (g k • v0) := by
      rw [map_to_residue_field_smul, bilinear_form_smul_invariant_1]
    have e2 := pairing_sub_le_dist_mul_norm (g k • v0) (w.A.map_105 P (g k • ω)) (w.A.map_105 P ω)
    have spe_100 : dist (w.A.map_105 P (g k • ω)) (w.A.map_105 P ω) ≤ δ := le_trans (w.dist_residue_map_le_1 P _ _) (homogeneous_component_mem_move k)
    have finite_prime_condition_of_max_valuation_diff := pairing_sub_le_dist_mul_norm (w.A.map_105 P ω) (g k • v0) (u k)
    rw [DenseRationalPlaceSystem.integrality_test_map_residue] at finite_prime_condition_of_max_valuation_diff
    rw [matrix_family_pairing_comm (g k • v0), matrix_family_pairing_comm (g k • v0), hgn] at e2
    have h5 : isi_100 v0 * dist (w.A.map_105 P (g k • ω)) (w.A.map_105 P ω) ≤ δ * isi_100 v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left spe_100 (matrix_norm_nonneg _)
    have abv_100 : isi_100 ω * dist (g k • v0) (u k) ≤ isi_100 ω * (√C * base_change_morphism) :=
      mul_le_mul_of_nonneg_left (h_le_5636 k) (matrix_norm_nonneg _)
    linarith
  have hM := PrimeResidues_1.joint_prime_weight_estimate (w.A.res P) hK hq h_loc_8479 is_term_sum hsi
  have h_loc_12930 := PrimeResidues_1.joint_trace_norm_bound (w.A.res P) hK hq (X := X) (P := (P : ℕ)) h_loc_8479
  have hv' := PrimeResidues_1.prime_power_equivariant_estimate w hq S hS hS0 P hn h_loc_8479 is_term_sum hsi hκ₁ hT hpos
  have h_loc_22664 := PrimeResidues_1.finite_auxiliary_estimate w hq S hS hS0 h_loc_8479
  have h_loc_3284 := PrimeResidues_1.card_mul_gap_le Finset.univ (w.A.map_105 P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, DenseRationalPlaceSystem.integrality_test_map_residue, h_loc_12930] at h_loc_3284
  have analytic_geometry : 0 ≤ C := by positivity
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  have h_le_1528 : 0 ≤ base_change_morphism := by rw [h_le_170, exists_uniform_approximation_exponent]; positivity
  have h_loc_10993 : isi_100 ω ^ 2 = ∑ α, (isi_100 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) + n * Real.log P) := h_loc_22664
  have hS2 : ∀ α, isi_100 (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (matrix_norm_nonneg (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt adj_101, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have h_le_6571 : ∀ α, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (change_modulus_1 (Ω α) (v α) (X α)) :=
      (h_loc_20584 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq hL]
    refine Real.sqrt_le_sqrt (le_trans (entropy_le_log_card_of_loc hL) ?_)
    rw [ZMod.card]; exact h_loc_24748 α
  have h_mem_2400 : ∀ α, |matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (abs_bilinear_form_le_1 _ _) ?_
    calc isi_100 (S α (X α)) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (h_le_6571 α) (matrix_norm_nonneg _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt adj_101]
  exact PrimeResidues_1.coordinate_length_scale_estimate n hn (Lv := fun α => Real.log (v α)) (paired_coordinate_locus_1 := fun α => isi_100 (S α (X α)) ^ 2)
    (h_arg_13799 := fun α => matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α)))) (s := fun α => (is_term_sum α : ℝ))
    h_le_6690 h_loc_334 hLP h_loc_24748 (fun α => (is_term_sum α).2) hκ₁ h_ne_zero_819 h_le_1528 hS2 h_loc_8795 h_mem_2400 h_loc_10993 h_le_1818 h_loc_3284 hv' hγ

end com_125
