import P.MatrixDimensionBound_M81703
import P.ExponentMulLogWeight_M84365
import P.NumberFieldIdealConditionHolds_M55077
import P.InfiniteNormPos_M48049
import P.ExteriorCoordinateSubspaceSmul_M17469
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem local_forms_nonzero {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) :
    linear_forms_place_weight L T h_loc_6440 arithmetic_parameter_bound_3 x = -Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) / (Module.finrank ℚ K : ℝ) := by
  rw [local_linear_forms_height_bound L T h_loc_6440 arithmetic_parameter_bound_3 hx hI hT]
  unfold linear_forms_place_weight
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i)
      ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (h_loc_6440 w i) ⬝ᵥ x)) - Real.log (infiniteNorm_1 w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (infinite_norm_pos w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x)) - Real.log (finite_place_vector_value v x)) := by
    intro v wed_100
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (finite_place_vector_value_pos_1 v hx).ne' (FinitePlace.pos_iff.mpr (hT v wed_100 i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem integral_family_bound_1 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (h_arg_10363 : ℕ → ℕ) (hMin : exists_adelic_basis_of_local_frames) (hMk : uniform_absolute_bound_condition C₃) (h_arg_13460 : uniform_ternary_bound_spec C₇)
    (hSP : admissible_height_bound h_arg_10363) (h_le_527 : uniform_degree_condition_2 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : linear_forms_height_bound (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight_1 L)))
    (h_le_4430 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight_1 L)) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R)
    (hF : Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t : ℝ) * log_height_linear_family L < affineHeight_1 x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), linear_forms_subspace_condition L U ∧ x ∈ U) ∨
      linear_forms_place_weight L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight_1 x +
        (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ)) := by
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
  obtain ⟨hD, h_loc_17465, h_lt_325, -⟩ := h_arg_3720 K n R L T
  obtain ⟨h_mem_1283, exists_arithmetic_projector_bounds⟩ := lattice_period_condition_holds K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_loc_9470
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast form_nonneg_of_mem
  have h_loc_4634 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = log_height_linear_family L := ⟨_, rfl⟩
  have h_mem_1351 : H = 1 + listHeight_1 L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have h_loc_12741 : 1 ≤ H := by
    rw [h_mem_1351]
    linarith
  rw [← hH] at hA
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
  have h_le_4816 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [h_mem_1351]; linarith) (Nat.cast_nonneg _)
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
  have h_le_8577 : c ≤ (h_arg_10363 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [h_mem_1351]; linarith) (Nat.cast_nonneg _)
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
  have h_loc_16410 : (0 : ℝ) ≤ H := by linarith
  have h_le_5470 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (kappa38_1 G C₃ C₇ Cₛ h_arg_10363 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [h_loc_4851]; linarith) h_loc_16410
  have hsS : number_field_height_bound_2 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : number_field_height_bound_2 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have ite_102 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h_mem_1351]
      linarith
    rw [e]
    linarith
  have h_le_683 : number_field_height_bound_2 K h₁ + S₀ ≤ M * H := by
    have e : number_field_height_bound_2 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have ist_101 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + h_arg_10363 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) h_loc_12741
      linarith
    have ite_101 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_arg_10363 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right h_loc_16936 h_loc_16410
    have ite_102 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h_mem_1351]
      linarith
    have fou_104 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_arg_10363 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + h_arg_10363 d * H) := by
      ring
    rw [e, h_loc_5334]
    linarith
  have h_le_2507 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (number_field_height_bound_2 K h₁ + S₀) ≤ affineHeight_1 x := by
    rw [← hg]
    have ist_101 : g * (number_field_height_bound_2 K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left h_le_683 hg0
    have ite_101 := h_le_5470 (g * M) h_le_8841
    have ite_102 : g * (M * H) = g * M * H := by ring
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
      Real.log (finite_place_finset_weight T) / d + affineHeight_1 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, h_le_1442, weight_difference_bound⟩ := hE
    have val_151 : 1 ≤ k := le_trans h_le_1182 h_le_1442
    have hω := h_le_527 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ h_loc_22133 h_le_8426 T h_loc_6440 arithmetic_parameter_bound_3 hF' a b xs lam eval2_smul_of_is_homogeneous (affineHeight_1 x) S₀ h_le_277 h_le_3715 h_le_3214 k hk val_151 weight_difference_bound
      h_le_2507
    rw [hu₁] at hω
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
      have ist_101 : (C₇ n R d : ℝ) * number_field_height_bound_2 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have ite_101 := mul_le_mul_of_nonneg_right ist_101
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have fou_104 := h_le_5470 _ h_arg_14250
      linarith
    rw [hs₁] at weight_difference_bound
    have hN1 : 0 ≤ Real.log (finite_place_finset_weight T) / d := div_nonneg h_loc_17465 (by linarith)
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
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight_1 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (finite_place_finset_weight T) / d := ⟨_, rfl⟩
    have has_matrix_derivative_at_ratio : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have tan_101 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg exists_arithmetic_projector_bounds hq.le
    have h_loc_5653 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg h_loc_17465 (by linarith)
    have hle_121 : ∀ k (hk : k < n), com_109 ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk h_le_1442
      have := hE k hk h_le_1442
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := successive_parameter_bound lam mul_map_div_of_fixed hlm h_le_1182 h_le_7352 (fun _ => h_le_555)
      (add_nonneg h_loc_5653 tan_101) hle_121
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
    have h_loc_17394 : (d : ℝ) * ν = Real.log (finite_place_finset_weight T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have h_mem_842 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (finite_place_finset_weight T) + d * (ε' / 2) := by
      have ist_101 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have ite_101 := mul_le_mul_of_nonneg_left hlo_102 (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [h_loc_17394] at e
      linarith
    have uniform_intermediate_valuation_condition_1 := hMk n R d K hd L' h₁ h_loc_22133 h_le_8426 T h_loc_6440 arithmetic_parameter_bound_3 hF' a b xs lam eval2_smul_of_is_homogeneous
    rw [Real.log_prod (fun j _ => (mul_map_div_of_fixed j).ne')] at uniform_intermediate_valuation_condition_1
    have h_le_3028 := (abs_le.mp uniform_intermediate_valuation_condition_1).1
    have hV := integral_rescaling_forms L L' m h_loc_4748 (fun r j => (h_loc_22133 r j).1) T h_loc_6440 arithmetic_parameter_bound_3 h_le_2045 h_ne_zero_1035 hm
      h_le_5786 h_ne_zero_1233 hT''
    rw [← ha, ← hb, hd] at hV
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
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have ist_101 := mul_le_mul_of_nonneg_left hsS h3
      have ite_101 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have deriv_eq_sub_base_value : (n : ℝ) * c ≤ d * ((n : ℝ) * h_arg_10363 d * H) := by
      have ist_101 := mul_le_mul_of_nonneg_left h_le_8577 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have ite_101 : (n : ℝ) * h_arg_10363 d * H ≤ d * ((n : ℝ) * h_arg_10363 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have coordinate_ratio_bound : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have ist_101 := mul_le_mul_of_nonneg_left h_le_4816 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, int_109⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (h_arg_10363 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have map_zeta_ratio : 2 * ((t : ℝ) + 1) * Z * H ≤ affineHeight_1 x := by
      have := h_le_5470 _ h_mem_91
      rw [int_109]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have h_loc_23581 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have h_loc_478 : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * h_arg_10363 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [int_109]
      linarith
    have h_loc_3471 : -Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight_1 x) + (n.choose 2 : ℝ) * Real.log (finite_place_finset_weight T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight_1 x) = n * (d * affineHeight_1 x) + d * ε' := by
        rw [hε']
        ring
      rw [← h_loc_20574, e]
      linarith
    rw [local_forms_nonzero L T h_loc_6440 arithmetic_parameter_bound_3 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / d) * d = (n.choose 2 : ℝ) * Real.log (finite_place_finset_weight
        T) := by
      rw [mul_assoc, div_mul_cancel₀ _ has_matrix_derivative_at_ratio]
    rw [add_mul, e]
    linarith

theorem combined_independence_bound_of_uniform_estimates : combined_independence_bound_criterion := by
  intro G C₃ C₇ Cₛ h_arg_10363 hMin hMk h_arg_13460 h_loc_1282 h_loc_23042 hSc hSP h_le_527 n R d t hn K _ _ hd L x hx hno hA T h_loc_6440 arithmetic_parameter_bound_3
    hF
  obtain ⟨-, -, -, -, -, h_monic_9, h_arg_3720, -⟩ := number_field_ideal_condition_holds_1
  obtain ⟨-, -, h_lt_325, -⟩ := h_arg_3720 K n R L T
  obtain ⟨m, hm, hInt, h_le_4430⟩ := hSc n R d K hd L
  have hB : ((matrix_dimension_bound_2 n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold matrix_dimension_bound_2
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases integral_family_bound_1 G C₃ C₇ Cₛ h_arg_10363 hMin hMk h_arg_13460 hSP h_le_527 hn hd L m hm hInt h_le_4430 T h_loc_6440
    arithmetic_parameter_bound_3 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := h_monic_9 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight_1 L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := h_loc_23042 n K U hU.2.1
    have h_loc_12778 := h_loc_1282 n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight_1 L + n ≤ ((n : ℝ) + 1) * (1 + listHeight_1 L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end ExplicitBounds_1.EffectiveSubspace_1
