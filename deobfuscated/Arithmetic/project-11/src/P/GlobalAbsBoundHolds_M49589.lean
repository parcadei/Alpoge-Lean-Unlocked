import P.ComplexTransformMatrixEstimate_M16428
import P.NumberFieldIdealConditionHolds_M55077
import P.InfiniteNormPos_M48049
import P.ExteriorCoordinateSubspaceSmul_M17469
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}


set_option maxHeartbeats 600000 in
theorem number_field_submodule_criterion : number_field_submodule_condition_1 := by
  intro G C₃ C₇ Cₛ h_arg_10363 hMin hMk h_arg_13460 hSc hSP h_le_527 n R d t hn K _ _ hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx hlhs hA
  obtain ⟨hHs, h_le_610, lattice_period_condition_holds, -, -, -, h_arg_3720, h_loc_1100⟩ := number_field_ideal_condition_holds_1
  by_cases hD0 : (∃ w i, L (h_loc_6440 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, wed_100, i, h0⟩
    · exact ⟨h_loc_6440 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨arithmetic_parameter_bound_3 v i, (hF.2 v wed_100).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have form_nonneg_of_mem : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (h_loc_6440 w₀ ⟨0, form_nonneg_of_mem⟩)
  have h_loc_9470 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, h_loc_17465, h_lt_325, h_loc_12741⟩ := h_arg_3720 K n R L T
  obtain ⟨h_mem_1283, exists_arithmetic_projector_bounds⟩ := lattice_period_condition_holds K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_loc_9470
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast form_nonneg_of_mem
  have h_loc_4634 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : transfer_derivation_bounds L T = 1 + listHeight_1 L + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T) := rfl
  obtain ⟨m, hm, hInt, h_le_4430⟩ := hSc n R d K hd L
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight_1 L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have h_loc_4748 : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have h_loc_22133 : linear_forms_height_bound L' h₁ := by
    intro r j
    rw [h_loc_4748, hh₁]
    exact hInt r j
  have h_le_8426 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_4816 : h₁ ≤ (Cₛ n R d : ℝ) * transfer_derivation_bounds L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  have h_le_5786 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact h_le_4430 r
  have h_loc_22619 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_le_5518 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (h_loc_22619 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Fra_100 L' T h_loc_6440 arithmetic_parameter_bound_3 := ⟨fun w => h_le_5518 _ (hF.1 w), fun v wed_100 => h_le_5518 _ (hF.2 v wed_100)⟩
  obtain ⟨μ, hμ, h_loc_12518, h_lt_1292, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h_arg_10363 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_8577 : c ≤ (h_arg_10363 d : ℝ) * transfer_derivation_bounds L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at h_lt_1292
  rw [← hx', ← hc] at hμf
  have h_le_2045 : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have h_ne_zero_1035 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact h_loc_12518 j
  have h_loc_7661 : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (h_loc_6440 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [h_loc_7661]
    exact mul_ne_zero (mul_ne_zero (h_loc_22619 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x' ≠ 0 := fun v wed_100 i => by
    rw [h_loc_7661]
    exact mul_ne_zero (mul_ne_zero (h_loc_22619 _) hμ) (hT v wed_100 i)
  have h_ne_zero_1233 : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x' ≠ 0 := fun v wed_100 i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v wed_100 i)
  have hgx' : affineHeight_1 x' = affineHeight_1 x := by
    rw [hx']
    exact hHs K n x μ hμ
  have h_loc_20574 : lhs L T h_loc_6440 arithmetic_parameter_bound_3 x' = lhs L T h_loc_6440 arithmetic_parameter_bound_3 x := by
    rw [hx']
    exact h_le_610 K n R L T h_loc_6440 arithmetic_parameter_bound_3 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => finite_place_exponent v (L' (arithmetic_parameter_bound_3 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (h_loc_6440 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have h_loc_3002 : x' ∈ exists_kernel_vector_or_bounded_multiplier (DerivationEmbeddingInvariance.relations_of_local_forms L' T h_loc_6440 arithmetic_parameter_bound_3) a := by
    rw [ha]
    exact integral_form_evaluation L' T h_loc_6440 arithmetic_parameter_bound_3 (fun r j => (h_loc_22133 r j).1) h_ne_zero_1035 hT'
  have admissible_forms_criterion : weighted_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L' T h_loc_6440 arithmetic_parameter_bound_3) b x' = 1 := by
    rw [hb]
    exact nonzero_form_value_bound L' T h_loc_6440 arithmetic_parameter_bound_3 form_nonneg_of_mem hI'
  have h_le_4945 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have h_le_2784 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affineHeight_1 x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := place_dot_product_le w (fun j => (h_loc_22133 r j).2) x'
      have h2 := h_lt_1292 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm_1 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight_1 x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, h_loc_5334⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have h_le_277 : 0 ≤ S₀ := by
    rw [h_loc_5334]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight_1 x + S₀ := by
    rw [hB, h_loc_5334]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) h_loc_4634
    linarith
  have h_le_3715 : ∀ w i, b w i ≤ affineHeight_1 x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have h_le_3214 : -adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L' T h_loc_6440 arithmetic_parameter_bound_3) a b ≤ d * (R * affineHeight_1 x + S₀) := by
    have h1 := integral_frame_bound L' T h_loc_6440 arithmetic_parameter_bound_3 hF' (fun r j => (h_loc_22133 r j).1) h_ne_zero_1035 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight_1 x + S₀) := by
          rw [hB, h_loc_5334]
          ring
  obtain ⟨xs, lam, eval2_smul_of_is_homogeneous⟩ := hMin n R K L' T h_loc_6440 arithmetic_parameter_bound_3 hF' a b
  obtain ⟨mul_map_div_of_fixed, hlm⟩ := h_loc_1100 K n R L' T h_loc_6440 arithmetic_parameter_bound_3 hF' a b xs lam eval2_smul_of_is_homogeneous
  have hli : LinearIndependent K xs := eval2_smul_of_is_homogeneous.1
  have htop : exists_unimodular_of_eval_independent xs n = ⊤ := row_span_eq_top hli
  obtain ⟨com_109, matrix_comparison_of_local_data, h_arg_1844⟩ : ∃ com_109, x' ∈ exists_unimodular_of_eval_independent xs com_109 ∧ ∀ k < com_109, x' ∉ exists_unimodular_of_eval_independent xs k := by
    classical
    have hex : ∃ k, x' ∈ exists_unimodular_of_eval_independent xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have h_le_1182 : 1 ≤ com_109 := by
    rcases Nat.eq_zero_or_pos com_109 with h0 | h0
    · rw [h0, row_span_zero, Submodule.mem_bot] at matrix_comparison_of_local_data
      exact absurd matrix_comparison_of_local_data h_le_2045
    · exact h0
  have h_le_7352 : com_109 ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact h_arg_1844 n hcon (by rw [htop]; exact Submodule.mem_top)
  have h_le_555 : lam ⟨com_109 - 1, by omega⟩ ≤ 1 := by
    have h1 := (eval2_smul_of_is_homogeneous.2 ⟨com_109 - 1, by omega⟩).2.2 x' h_loc_3002 (h_arg_1844 (com_109 - 1) (by omega))
    rwa [admissible_forms_criterion] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + h_arg_10363 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have h_loc_4851 : (kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38_1
    push_cast
    ring
  obtain ⟨h_lt_1269, h_loc_16936, h_le_8841, h_arg_14250, h_mem_91⟩ := parameter_bound_nonneg (C₃ n R d) (C₇ n R d) (Cₛ n R d) (h_arg_10363 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at h_le_8841 h_arg_14250 h_mem_91
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have h_loc_9034 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have matrix_differential_eq : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have h_loc_16410 : (0 : ℝ) ≤ transfer_derivation_bounds L T := by linarith
  have h_le_5470 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * transfer_derivation_bounds L T ≤ (kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t : ℝ) * transfer_derivation_bounds L T := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [h_loc_4851]; linarith) h_loc_16410
  have hsS : number_field_height_bound_2 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * transfer_derivation_bounds L T := by
    have e : number_field_height_bound_2 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have h_le_683 : number_field_height_bound_2 K h₁ + Real.log (finite_place_finset_weight T) + S₀ ≤ M * transfer_derivation_bounds L T := by
    have e : number_field_height_bound_2 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have ist_101 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * transfer_derivation_bounds L T + Cₛ n R d * transfer_derivation_bounds L T + h_arg_10363 d * transfer_derivation_bounds L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * transfer_derivation_bounds L T := le_mul_of_one_le_right (by linarith) h_loc_12741
      linarith
    have ite_101 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_arg_10363 d)) * transfer_derivation_bounds L T ≤ M * transfer_derivation_bounds L T :=
      mul_le_mul_of_nonneg_right h_loc_16936 h_loc_16410
    have ite_102 : 1 + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T) ≤ transfer_derivation_bounds L T := by
      rw [hhh']
      linarith
    have fou_104 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_arg_10363 d)) * transfer_derivation_bounds L T =
        transfer_derivation_bounds L T + Cₛ n R d * transfer_derivation_bounds L T + R * (n * transfer_derivation_bounds L T + Cₛ n R d * transfer_derivation_bounds L T + h_arg_10363 d * transfer_derivation_bounds L T) := by
      ring
    rw [e, h_loc_5334]
    linarith
  have h_le_2507 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (number_field_height_bound_2 K h₁ + Real.log (finite_place_finset_weight T) + S₀) ≤ affineHeight_1 x := by
    rw [← hg]
    have ist_101 : g * (number_field_height_bound_2 K h₁ + Real.log (finite_place_finset_weight T) + S₀) ≤ g * (M * transfer_derivation_bounds L T) :=
      mul_le_mul_of_nonneg_left h_le_683 hg0
    have ite_101 := h_le_5470 (g * M) h_le_8841
    have ite_102 : g * (M * transfer_derivation_bounds L T) = g * M * transfer_derivation_bounds L T := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos form_nonneg_of_mem 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos form_nonneg_of_mem 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h_loc_4055 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have exc_101 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h_loc_2723 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have h_loc_15425 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, com_109 ≤ k ∧
      affineHeight_1 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    obtain ⟨k, hk, h_le_1442, weight_difference_bound⟩ := hE
    have val_151 : 1 ≤ k := le_trans h_le_1182 h_le_1442
    have hω := h_le_527 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ h_loc_22133 h_le_8426 T h_loc_6440 arithmetic_parameter_bound_3 hF' a b xs lam eval2_smul_of_is_homogeneous (affineHeight_1 x) S₀ h_le_277 h_le_3715 h_le_3214 k hk val_151 weight_difference_bound
      h_le_2507
    rw [hu₁] at hω
    rw [hs₁] at weight_difference_bound
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight_1 x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight_1 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight_1 (plucker_coordinates (first_rows xs k hk.le)) ≤
        affineHeight_1 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω h_loc_9034
    have spe_100 : (C₇ n R d : ℝ) * number_field_height_bound_2 K h₁ < affineHeight_1 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have ist_101 : (C₇ n R d : ℝ) * number_field_height_bound_2 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * transfer_derivation_bounds L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have ite_101 := mul_le_mul_of_nonneg_right ist_101
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have fou_104 := h_le_5470 _ h_arg_14250
      linarith
    have h_loc_7943 := h_arg_13460 n R d K hd L' h₁ h_loc_22133 h_le_8426 T h_loc_6440 arithmetic_parameter_bound_3 hF' a b xs lam eval2_smul_of_is_homogeneous k hk val_151
      (by linarith)
    refine ⟨exists_unimodular_of_eval_independent xs k, plucker_span_eq L hli hk val_151 ?_, ?_⟩
    · have e := exterior_coordinate_subspace_smul_1 L h_loc_22619 (plucker_coordinates (first_rows xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact h_loc_7943
    · have h1 : x' ∈ exists_unimodular_of_eval_independent xs k := exists_unimodular_transform xs h_le_1442 matrix_comparison_of_local_data
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    exfalso
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight_1 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have tan_101 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg exists_arithmetic_projector_bounds hq.le
    have hle_121 : ∀ k (hk : k < n), com_109 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk h_le_1442
      have := hE k hk h_le_1442
      rwa [hs₁, ← hq'] at this
    have hsum := successive_parameter_bound lam mul_map_div_of_fixed hlm h_le_1182 h_le_7352 (fun _ => h_le_555) tan_101 hle_121
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight_1 x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hlo_102 : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have uniform_intermediate_valuation_condition_1 := hMk n R d K hd L' h₁ h_loc_22133 h_le_8426 T h_loc_6440 arithmetic_parameter_bound_3 hF' a b xs lam eval2_smul_of_is_homogeneous
    rw [Real.log_prod (fun j _ => (mul_map_div_of_fixed j).ne')] at uniform_intermediate_valuation_condition_1
    have h_le_3028 := (abs_le.mp uniform_intermediate_valuation_condition_1).1
    have h_mem_842 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans hlo_102) (by linarith)
    have hV := local_forms_height_estimate L L' m h_loc_4748 T h_loc_6440 arithmetic_parameter_bound_3 h_le_2045 h_ne_zero_1035 hm h_le_5786 h_ne_zero_1233 hT''
    rw [← ha, ← hb, hd] at hV
    have has_matrix_derivative_at_ratio : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (relativeLogHeight_1 x) = d * affineHeight_1 x := by
      have e : affineHeight_1 x = Real.log (relativeLogHeight_1 x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have h_loc_9606 : 0 < lhs L T h_loc_6440 arithmetic_parameter_bound_3 x' := local_forms_nonvanishing L T h_loc_6440 arithmetic_parameter_bound_3 h_le_2045 h_ne_zero_1233 hT''
    have coefficient_norm_4 : Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x') ≤ -(n * (d * affineHeight_1 x)) - d * ε' := by
      have h1 := Real.log_le_log h_loc_9606 (h_loc_20574.symm ▸ hlhs)
      rw [Real.log_rpow h_mem_1283, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * affineHeight_1 x) =
          -(n * (d * affineHeight_1 x)) - d * ε' := by
        rw [hε']
        ring
      linarith
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm_1 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos w h_le_2045) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finite_place_vector_value v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x') ≤ d * affineHeight_1 x + c := by
      have h1 : Real.log (relativeLogHeight_1 x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x') +
          Real.log (∏ᶠ v : FinitePlace K, finite_place_vector_value v x') := by
        unfold relativeLogHeight_1
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infinite_norm_pos w h_le_2045) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight_1 x') = d * affineHeight_1 x := by
        have e : affineHeight_1 x' = Real.log (relativeLogHeight_1 x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finite_place_vector_value v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have h_loc_21665 := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have derivation_coordinate_eq_sum : (C₃ n R d : ℝ) * number_field_height_bound_2 K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * transfer_derivation_bounds L T) := by
      have ist_101 := mul_le_mul_of_nonneg_left hsS h3
      have ite_101 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * transfer_derivation_bounds L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * transfer_derivation_bounds L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have deriv_eq_sub_base_value : (n : ℝ) * c ≤ d * ((n : ℝ) * h_arg_10363 d * transfer_derivation_bounds L T) := by
      have ist_101 := mul_le_mul_of_nonneg_left h_le_8577 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have ite_101 : (n : ℝ) * h_arg_10363 d * transfer_derivation_bounds L T ≤ d * ((n : ℝ) * h_arg_10363 d * transfer_derivation_bounds L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have tensor_valuation_bound : (n : ℝ) * Real.log (finite_place_finset_weight T) ≤ d * ((n : ℝ) * transfer_derivation_bounds L T) := by
      have h1 : Real.log (finite_place_finset_weight T) ≤ transfer_derivation_bounds L T := by
        rw [hhh']
        linarith
      have ist_101 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have ite_101 : (n : ℝ) * transfer_derivation_bounds L T ≤ d * ((n : ℝ) * transfer_derivation_bounds L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have coordinate_ratio_bound : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * transfer_derivation_bounds L T) := by
      have ist_101 := mul_le_mul_of_nonneg_left h_le_4816 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have int_109 : (d : ℝ) * (ε' / 2) ≤ d * (transfer_derivation_bounds L T * ((n : ℝ) * (h_arg_10363 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * transfer_derivation_bounds L T) +
          d * ((n : ℝ) * h_arg_10363 d * transfer_derivation_bounds L T) + d * ((n : ℝ) * transfer_derivation_bounds L T) +
          d * ((n : ℝ) * Cₛ n R d * transfer_derivation_bounds L T) = d * (transfer_derivation_bounds L T * ((n : ℝ) * (h_arg_10363 d + Cₛ n R d + 1) +
            (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * affineHeight_1 x + c) = n * (d * affineHeight_1 x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left int_109 (by linarith : (0 : ℝ) < d)
    have hH : affineHeight_1 x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (h_arg_10363 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * transfer_derivation_bounds L T := by
      have e : affineHeight_1 x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := h_le_5470 _ h_mem_91
    linarith

theorem global_abs_bound_holds : effective_subspace_bound_of_height_bounds := by
  intro G C₃ C₇ Cₛ h_arg_10363 hMin hMk h_arg_13460 h_loc_1282 h_loc_23042 hSc hSP h_le_527 n R d t hn K _ _ hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, h_monic_9, h_arg_3720, -⟩ := number_field_ideal_condition_holds_1
  obtain ⟨hD, h_loc_17465, h_lt_325, h_loc_12741⟩ := h_arg_3720 K n R L T
  have hhh' : transfer_derivation_bounds L T = 1 + listHeight_1 L + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T) := rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h_loc_4851 : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t : ℝ) := by
    unfold kappa38_1
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + h_arg_10363 d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have h_loc_16410 : (0 : ℝ) ≤ transfer_derivation_bounds L T := by linarith
  rcases number_field_submodule_criterion G C₃ C₇ Cₛ h_arg_10363 hMin hMk h_arg_13460 hSc hSP h_le_527 n R d t hn K hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x
    hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := h_monic_9 K n R L r hr0
    have e1 : transfer_derivation_bounds L T ≤ (kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t : ℝ) * transfer_derivation_bounds L T := by
      have : (1 : ℝ) ≤ kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left h_loc_16410 this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have h_loc_22619 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : linear_forms_subspace_condition (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [exterior_coordinate_subspace_smul_1 L h_loc_22619]; exact hU.2.2⟩
    have h_loc_13208 : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + listHeight_1 L) := mul_nonneg hs (by linarith)
    have h_loc_12778 := h_loc_1282 n R K (fun r => (m r : K) • L r) _ hInt h_loc_13208 U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := h_loc_23042 n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + listHeight_1 L) ≤ Cₛ n R d * transfer_derivation_bounds L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * transfer_derivation_bounds L T := le_mul_of_one_le_right (by linarith) h_loc_12741
    have spe_100 : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + listHeight_1 L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * transfer_derivation_bounds L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have ist_101 := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + listHeight_1 L) + n ≤ (Cₛ n R d + n) * transfer_derivation_bounds L T) this
      linarith
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right (hK.trans h_loc_4851) h_loc_16410
    linarith

end ExplicitBounds_1.EffectiveSubspace_1
