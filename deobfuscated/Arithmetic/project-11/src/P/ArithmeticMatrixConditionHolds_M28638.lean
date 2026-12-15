import P.MinorMatrixRowEvaluation_M37540
import P.SumOverSubsetsEqBinomialMulSum_M67815
import P.MatrixDimensionBound_M81703
import P.LogNormLePlaceWeight_M28215
section
noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1 _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem arithmetic_matrix_condition_holds_2 : arithmetic_matrix_condition_5 := by
  intro complex_transform_condition C₃ h_arg_1109 hH hM hE hCB h_loc_17611 h_loc_16229 h_le_6042 n R d s u hn K _ _ hd L h₁ hL hh₁ T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518 a b x lam
    stable_subspace_of_commuting_span h S₀ h_loc_5334 hb hV k hk val_151 weight_difference_bound hG
  classical
  set X := number_field_height_bound_2 K h₁ + S₀ with hX
  set GradedFractionGenerators : ℝ := (kappa37_1 complex_transform_condition C₃ h_arg_1109 n R d s u : ℝ) with h_mem_2016
  set h_loc_2461 := complex_transform_condition (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with h_arg_6827
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have adj_101 : 0 ≤ Real.log (finite_place_finset_weight T) := by
    apply Real.log_nonneg
    unfold finite_place_finset_weight
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h_loc_11426 : 1 ≤ number_field_height_bound_2 K h₁ := by simp only [number_field_height_bound_2]; linarith
  have h_le_1667 : h₁ ≤ X := by simp only [hX, number_field_height_bound_2]; linarith
  have h_le_275 : number_field_height_bound_2 K h₁ ≤ X := by simp only [hX]; linarith
  have h_le_3354 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have h_loc_13037 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h_loc_2710 : (0 : ℝ) ≤ h_arg_1109 n R d := Nat.cast_nonneg _
  have h_loc_16833 : (0 : ℝ) ≤ h_loc_2461 := Nat.cast_nonneg _
  have h_loc_16669 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_loc_21429 : ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_loc_2461) ≤ GradedFractionGenerators := by
    have hsum : (h_loc_2461 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (complex_transform_condition (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (complex_transform_condition (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_loc_2461)
        ≤ ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (complex_transform_condition (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = GradedFractionGenerators := by
          simp only [h_mem_2016, kappa37_1]
          push_cast
          ring
  have h_loc_4853 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + h_arg_1109 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_loc_4853 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have h_loc_3843 : ((n.factorial : ℝ) + 1) * h_loc_2461 ≤ GradedFractionGenerators := by
    refine le_trans ?_ h_loc_21429
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * h_loc_2461 ≤ ((n.factorial : ℝ) + 1) * (1 + h_loc_2461) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + h_loc_2461)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have h_loc_8712 : ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ GradedFractionGenerators := by
    refine le_trans ?_ h_loc_21429
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + h_loc_2461) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + h_loc_2461)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have h_loc_19400 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) ≤ GradedFractionGenerators := by
    refine le_trans ?_ h_loc_21429
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + h_loc_2461) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have le_one_sub_inv_mul : (1 : ℝ) ≤ 1 + h_loc_2461 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1)
        = (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + h_loc_2461)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have continuous_matrix_eq : 1 ≤ GradedFractionGenerators := le_trans hP2 h_loc_8712
  have hGX : GradedFractionGenerators * X ≤ h := hG
  have h_loc_10002 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) continuous_matrix_eq) hGX
  have log_height_linear_family : 0 < h := by linarith
  have form_nonneg_of_mem : 0 < n := by omega
  have hmono : Monotone lam := stable_subspace_of_commuting_span.monotone_of_adelic_basis
  have hx0 := (stable_subspace_of_commuting_span.2 ⟨0, form_nonneg_of_mem⟩).1
  have h_le_6593 := finite_place_matrix_bound_1 h_loc_17611 hL hh₁ T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518.1 b (h + S₀) hb (x ⟨0, form_nonneg_of_mem⟩) hx0.1
    (stable_subspace_of_commuting_span.1.ne_zero _)
  rw [← (stable_subspace_of_commuting_span.2 ⟨0, form_nonneg_of_mem⟩).2.1, hd] at h_le_6593
  have h_lt_480 : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have h_lt_668 : 0 < lam ⟨0, form_nonneg_of_mem⟩ := lt_of_lt_of_le h_lt_480 h_le_6593
  have h_lt_609 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le h_lt_668 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have h_le_3008 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_loc_16669
  have h_loc_203 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, form_nonneg_of_mem⟩) := by
    have := Real.log_le_log h_lt_480 h_le_6593
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have h_le_5427 : ∀ i, Real.log (lam ⟨0, form_nonneg_of_mem⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log h_lt_668 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set h_loc_21517 := ∑ i, Real.log (lam i) with h_loc_2737
  have hMk := hM n R d K hd L h₁ hL hh₁ T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518 a b x lam stable_subspace_of_commuting_span
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (h_lt_609 i).ne')] at hMk
  have h_subset_62 : (d : ℝ) * h_loc_21517 + adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b ≤ C₃ n R d * number_field_height_bound_2 K h₁ :=
    (abs_le.mp hMk).2
  have h_le_4254 : h_loc_21517 ≤ R * h + S₀ + C₃ n R d * number_field_height_bound_2 K h₁ := by
    have h2 : (C₃ n R d : ℝ) * number_field_height_bound_2 K h₁ ≤ d * (C₃ n R d * number_field_height_bound_2 K h₁) :=
      le_mul_of_one_le_left (mul_nonneg h_loc_13037 (by linarith)) exists_normalized_moment_derivative
    have : (d : ℝ) * h_loc_21517 ≤ d * (R * h + S₀ + C₃ n R d * number_field_height_bound_2 K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h_lt_1255 : k - 1 < n := by omega
  set field_tower_derivation_property_of_uniformity := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, h_lt_1255⟩) with h_arg_13521
  have h_loc_6187 : Real.log (finite_place_finset_weight T) / d + h / ((s : ℝ) + 1) ≤ field_tower_derivation_property_of_uniformity := weight_difference_bound
  have h_loc_10854 : h / ((s : ℝ) + 1) ≤ field_tower_derivation_property_of_uniformity := by linarith [div_nonneg adj_101 has_matrix_derivative_at_ratio]
  have h_le_3979 : 0 ≤ field_tower_derivation_property_of_uniformity := le_trans (div_nonneg log_height_linear_family.le (by positivity)) h_loc_10854
  obtain ⟨g, π, h_mem_1876, h_arg_12655, h_le_8060⟩ := hE n R d K hd L h₁ hL hh₁ T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518 a b x lam stable_subspace_of_commuting_span
  have h_exists_175 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, exc_101, h_ne_zero_181⟩ := h_arg_12655 j
      exact ⟨t, exc_101, h_ne_zero_181⟩
  have h_loc_18924 := plucker_first_rows_eq h_exists_175 k hk.le
  obtain ⟨ξ, y, h_ne_zero_246, h_arg_4997, h_arg_10462, h_arg_11728, h_le_870⟩ :=
    h_le_6042 K n k hk g (linear_independent_unitriangular stable_subspace_of_commuting_span.1 h_exists_175)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (h_mem_1876 j).1 i
  have h_loc_2761 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, blo_104, -, hyc⟩ := h_le_870 c
    rw [hyc]
    exact is_integral_det_1 _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, h_loc_2761 c i⟩
  have h_loc_8114 : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have h_loc_1705 : ∀ w, (projective_line_representative L (h_loc_6440 w)).det ≠ 0 := fun w => det_ne_zero_of_linear_independent_rows (h_le_5518.1 w)
  have h_loc_20710 : ∀ v ∈ T, (projective_line_representative L (arithmetic_parameter_bound_3 v)).det ≠ 0 :=
    fun v wed_100 => det_ne_zero_of_linear_independent_rows (h_le_5518.2 v wed_100)
  let field_absolute_value : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (subset_index_embedding n (n - k) I a)) = field_absolute_value
  let rat : ℝ := lam ⟨k - 1, h_lt_1255⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let norm_sq_mul_pow_le_sum_of_squares : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (h_arg_1109 n R d * number_field_height_bound_2 K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (subset_index_embedding n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (subset_index_embedding n (n - k) I j))) * F w I)
  have h_lt_762 : 0 < rat := div_pos (h_lt_609 _) (h_lt_609 _)
  have h_le_7093 : rat ≤ 1 := (div_le_one (h_lt_609 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact h_lt_762
    · exact one_pos
  have h_loc_18012 : ∀ w I, 0 < norm_sq_mul_pow_le_sum_of_squares w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (subset_index_embedding n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => h_lt_609 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (subset_index_embedding n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (subset_index_embedding_injective n (n - k) I)
  have hwy : ∀ w I c, w ((compound_matrix (n - k) (projective_line_representative L (h_loc_6440 w)) *ᵥ y c) I) ≤ norm_sq_mul_pow_le_sum_of_squares w I := by
    intro w I c
    obtain ⟨J, blo_104, h_loc_14297, hyc⟩ := h_le_870 c
    rw [hyc, ← (hCB K n (n - k) (projective_line_representative L (h_loc_6440 w)) (projective_line_representative L (h_loc_6440 w))).2.2]
    have dif_105 := h_loc_17611 K w.1 (n - k)
      (Matrix.of fun a b' => (projective_line_representative L (h_loc_6440 w) *ᵥ g (J.orderEmbOfFin blo_104 b')) (subset_index_embedding n (n - k) I
          a))
      (fun a => Real.exp (b w (subset_index_embedding n (n - k) I a)))
      (fun a => lam ((π w).symm (subset_index_embedding n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin blo_104 b'))
      (Real.exp (h_arg_1109 n R d * number_field_height_bound_2 K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (h_lt_609 _).le)
      (fun _ => (h_lt_609 _).le) (fun a b' => by
        have h1 := h_le_8060 w ((π w).symm (subset_index_embedding n (n - k) I a)) (J.orderEmbOfFin blo_104 b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have h_loc_25019 : min (∏ a, lam ((π w).symm (subset_index_embedding n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin blo_104 b')) ≤
        (∏ a, lam ((π w).symm (subset_index_embedding n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (subset_index_embedding n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (subset_index_embedding n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ field_absolute_value, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (subset_index_embedding n (n - k) I a)) = field_absolute_value := hc
        have key := subset_product_of_small_index hkp val_151 hp1 lam (fun i => (h_lt_609 i).le) hmono J blo_104
          h_loc_14297
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (h_lt_609 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (plucker_coordinates (fun b' => projective_line_representative L (h_loc_6440 w) *ᵥ g (J.orderEmbOfFin blo_104 b')) I)
        = w.1 (Matrix.of fun a b' =>
            (projective_line_representative L (h_loc_6440 w) *ᵥ g (J.orderEmbOfFin blo_104 b')) (subset_index_embedding n (n - k) I a)).det := rfl
      _ ≤ _ := dif_105
      _ ≤ norm_sq_mul_pow_le_sum_of_squares w I := by
        simp only [norm_sq_mul_pow_le_sum_of_squares]
        gcongr
  have h_le_2596 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos h_lt_762.le h_le_7093
    · simp
  have h_loc_20081 : ∀ w I, Real.log (norm_sq_mul_pow_le_sum_of_squares w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) + ∑ j, b w (subset_index_embedding n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (subset_index_embedding n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hle_121 : Real.exp (h_arg_1109 n R d * number_field_height_bound_2 K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (subset_index_embedding n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (subset_index_embedding n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => h_lt_609 _).ne'
    simp only [norm_sq_mul_pow_le_sum_of_squares]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf hle_121) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf hle_121) hP1, Real.log_mul hf hle_121, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (subset_index_embedding n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (subset_index_embedding n (n - k) I j)))
        (fun j _ => (h_lt_609 _).ne')]
    simp only [Real.log_exp]
    ring
  have h_loc_9746 : ∀ w, ∑ I, Real.log (F w I) ≤ -field_tower_derivation_property_of_uniformity := fun w => by
    let S : Finset (Fin n) := field_absolute_value.map (π w).toEmbedding
    have h_loc_14691 : field_absolute_value.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, h_loc_14691]
    have hr : subset_index_embedding n (n - k) (subsets_equiv_fin_choose n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [subset_index_embedding]
    have hc : cond w (subsets_equiv_fin_choose n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (subset_index_embedding n (n - k) (subsets_equiv_fin_choose n (n - k) ⟨S, hS⟩) a)) = field_absolute_value
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => h_le_2596 w I
    have h2 : Real.log (F w I₀) = -field_tower_derivation_property_of_uniformity := by
      simp only [F, hI₀, ↓reduceIte, rat, h_arg_13521]
      rw [← inv_div, Real.log_inv]
    linarith
  have h_le_6265 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (subset_index_embedding n (n - k) I j))) ≤
      h_loc_21517 - k * Real.log (lam ⟨0, form_nonneg_of_mem⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (subset_index_embedding n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (subset_index_embedding n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = h_loc_21517 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, form_nonneg_of_mem⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, form_nonneg_of_mem⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, form_nonneg_of_mem⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h_le_5427 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have h_loc_3525 : ∀ w I, ∑ j, b w (subset_index_embedding n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (subset_index_embedding n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have height_matrix_bound_of_local_estimates : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_le_5015 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have analytic_bound_of_normalizer_reduction : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ h_arg_1109 n R d * number_field_height_bound_2 K h₁ := mul_nonneg h_loc_2710 (by linarith)
  have h_loc_5730 : (0 : ℝ) ≤ C₃ n R d * number_field_height_bound_2 K h₁ := mul_nonneg h_loc_13037 (by linarith)
  have h_loc_1019 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) +
      C₃ n R d * number_field_height_bound_2 K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left h_le_1667 (Nat.cast_nonneg _)
    have definable_determinant_product_equations : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have bracket_quadratic_form_le : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have h_loc_14465 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right analytic_bound_of_normalizer_reduction (by linarith)
    have definable_formula_exists_arrays : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right h_loc_14465 hA) (mul_le_mul_of_nonneg_left bracket_quadratic_form_le (by positivity))
    have int_109 := factorial_growth_bound_2 n d (C₃ n R d) (h_arg_1109 n R d) (by omega)
    have eva_104 : (n : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) ≤ n * (h_arg_1109 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_275 h_loc_2710) (Nat.cast_nonneg _)
    have definable_exists_finite_coefficient_data : (C₃ n R d : ℝ) * number_field_height_bound_2 K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left h_le_275 h_loc_13037
    have normal_level_polynomial_bound : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left h_le_3354 (by
        positivity)
    have h_loc_11117 : (((n : ℝ) + 1) + n.factorial + n * h_arg_1109 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ GradedFractionGenerators * X :=
      mul_le_mul_of_nonneg_right (int_109.trans h_loc_8712) (by linarith)
    linarith
  have h_loc_7132 : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) log_height_linear_family
  have h_le_3587 : ∀ w I, Real.log (norm_sq_mul_pow_le_sum_of_squares w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [h_loc_20081]
    have e2 : ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) ≤ n * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have eval_zero_combination_eq_sq : (k : ℝ) * (-(Real.log (lam ⟨0, form_nonneg_of_mem⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) matrix_comparison_of_local_data
    linarith [h_loc_3525 w I, h_le_6265 w I, h_le_2596 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with blo_104
  have h_loc_4412 : J ≠ 0 := h_loc_7132.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (norm_sq_mul_pow_le_sum_of_squares w I) / J
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ w I, Real.exp (c w I * J) = norm_sq_mul_pow_le_sum_of_squares w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ h_loc_4412, Real.exp_log (h_loc_18012 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one h_loc_7132).mpr (h_le_3587 w I)
  have hper : ∀ w, ∑ I, Real.log (norm_sq_mul_pow_le_sum_of_squares w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * h_loc_21517 - field_tower_derivation_property_of_uniformity := fun w => by
    rw [Finset.sum_congr rfl fun I _ => h_loc_20081 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sum_over_subsets_eq_binomial_mul_sum hp1 (b w)
    have spe_100 : ∑ r, Real.log (lam ((π w).symm r)) = h_loc_21517 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (subset_index_embedding n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * h_loc_21517 := by
      rw [← spe_100]
      exact sum_over_subsets_eq_binomial_mul_sum hp1 fun r => Real.log (lam ((π w).symm r))
    have := h_loc_9746 w
    linarith
  have h_loc_2456 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (subset_index_embedding n (n - k) I j)
  have h_loc_12545 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_weight v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (subset_index_embedding n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sum_over_subsets_eq_binomial_mul_sum hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, finite_place_weight]
    rw [hs]
    ring
  have h_loc_19043 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (norm_sq_mul_pow_le_sum_of_squares w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ h_loc_4412]
  have h_loc_8016 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (norm_sq_mul_pow_le_sum_of_squares w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * h_loc_21517 - field_tower_derivation_property_of_uniformity) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (norm_sq_mul_pow_le_sum_of_squares w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * h_loc_21517 - field_tower_derivation_property_of_uniformity) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h_loc_2456] at hsum
    linarith [hsum]
  have h_loc_12148 : adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_weight v) := rfl
  have h_le_1871 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁)) ≤ n.factorial * (1 + h_arg_1109 n R d * number_field_height_bound_2 K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast choose_mul_factorial_le_factorial (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have spe_100 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have lie_103 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have finite_prime_condition_of_max_valuation_diff : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 lie_103) e1
    have integral_polynomial_hypothesis_of_aux_conditions : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left spe_100 lie_103) e1
    have eval_zero_combination_eq_sq : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) ≤
        n.factorial * (h_arg_1109 n R d * number_field_height_bound_2 K h₁) := mul_le_mul_of_nonneg_right integral_polynomial_hypothesis_of_aux_conditions hCs
    linarith
  have h_le_4818 : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      choose_mul_factorial_le_factorial (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have spe_100 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans spe_100
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * number_field_height_bound_2 K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * number_field_height_bound_2 K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left h_le_1871 has_matrix_derivative_at_ratio
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * number_field_height_bound_2 K h₁) ≤
          n.factorial * (C₃ n R d * number_field_height_bound_2 K h₁) := mul_le_mul_of_nonneg_right h_le_4818 h_loc_5730
      have map_ring_bifiltration_exp_mul_exp : (n.factorial : ℝ) * (C₃ n R d * number_field_height_bound_2 K h₁) ≤
          d * (n.factorial * (C₃ n R d * number_field_height_bound_2 K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) h_loc_5730) exists_normalized_moment_derivative
      have lie_bracket_matrix_intertwine : 1 + h_arg_1109 n R d * number_field_height_bound_2 K h₁ + C₃ n R d * number_field_height_bound_2 K h₁ ≤
          ((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left h_le_275 h_loc_2710, mul_le_mul_of_nonneg_left h_le_275 h_loc_13037]
      have bracket_eq_zero_of_fixed : (d : ℝ) * (n.factorial * (1 + h_arg_1109 n R d * number_field_height_bound_2 K h₁ + C₃ n R d * number_field_height_bound_2 K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lie_bracket_matrix_intertwine (by positivity)) has_matrix_derivative_at_ratio
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + h_arg_1109 n R d + 1) * X))) ≤
        d * (GradedFractionGenerators * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_19400 (by
          linarith : (0 : ℝ) ≤ X))
        has_matrix_derivative_at_ratio
      linarith
    have spe_100 : (d : ℝ) * (GradedFractionGenerators * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX has_matrix_derivative_at_ratio
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have h_loc_3827 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have h_ne_zero_41 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (finite_place_finset_weight T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [h_loc_19043, h_loc_12545, h_loc_3827]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [blo_104]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have h_ne_zero_1215 : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_arg_1109 n R d * number_field_height_bound_2 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * number_field_height_bound_2 K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ h_ne_zero_1215]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (finite_place_finset_weight T) ≤ d * field_tower_derivation_property_of_uniformity := by
      have e1 := mul_le_mul_of_nonneg_left h_loc_6187 has_matrix_derivative_at_ratio
      have e2 : (d : ℝ) * (Real.log (finite_place_finset_weight T) / d) = Real.log (finite_place_finset_weight T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have lift_compatibility_of_intertwining : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have level_subgroup_of_matrix_and_polynomial := mul_le_mul_of_nonneg_left h_subset_62 hm0
    rw [h_loc_12148] at level_subgroup_of_matrix_and_polynomial
    linarith [h_loc_8016, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - finite_place_weight_sum T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := log_norm_le_place_weight T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (matrix_row_evaluation (integral_minor_matrices L h_loc_8114 (n - k)) (finFunctionFinEquiv (arithmetic_parameter_bound_3 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v wed_100 I c'
    rw [minor_matrix_row_evaluation hCB L h_loc_8114 (n - k) (arithmetic_parameter_bound_3 v) (h_loc_20710 v wed_100)]
    obtain ⟨J, blo_104, -, hyc⟩ := h_le_870 c'
    change v ((compound_matrix (n - k) (projective_line_representative L (arithmetic_parameter_bound_3 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (projective_line_representative L (arithmetic_parameter_bound_3 v)) (projective_line_representative L (arithmetic_parameter_bound_3 v))).2.2]
    have dif_105 := h_loc_16229 K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (projective_line_representative L (arithmetic_parameter_bound_3 v) *ᵥ g (J.orderEmbOfFin blo_104 b')) (subset_index_embedding n (n - k) I
          i))
      (fun i => finite_place_weight v ^ (-(a v (subset_index_embedding n (n - k) I i) : ℤ)))
      (fun i b' => (h_mem_1876 (J.orderEmbOfFin blo_104 b')).2 v wed_100 _)
    calc v (plucker_coordinates (fun b' => projective_line_representative L (arithmetic_parameter_bound_3 v) *ᵥ g (J.orderEmbOfFin blo_104 b')) I)
        = v.1 (Matrix.of fun i b' =>
            (projective_line_representative L (arithmetic_parameter_bound_3 v) *ᵥ g (J.orderEmbOfFin blo_104 b')) (subset_index_embedding n (n - k) I i)).det := rfl
      _ ≤ _ := dif_105
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [finite_place_weight, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have h_le_2507 : (complex_transform_condition (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      packing_matrix_height (integral_minor_matrices L h_loc_8114 (n - k)) ≤ J := by
    have h_loc_17836 : (complex_transform_condition (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = h_loc_2461 := by
      rw [Nat.choose_symm hk.le]
    rw [h_loc_17836]
    have hB : integral_matrix_family_height (integral_minor_matrices L h_loc_8114 (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      integral_minor_height_le hL hh₁ (n - k)
    have hB1 : 1 ≤ integral_matrix_family_height (integral_minor_matrices L h_loc_8114 (n - k)) := le_max_left _ _
    have h_le_7457 : Real.log (integral_matrix_family_height (integral_minor_matrices L h_loc_8114 (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) h_le_1667 hh₁ (Nat.cast_nonneg _)
    have exists_bounded_lattice_generators_1 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have h_loc_12741 : packing_matrix_height (integral_minor_matrices L h_loc_8114 (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold packing_matrix_height
      have definable_determinant_product_equations : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have h_loc_15742 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right exists_bounded_lattice_generators_1 (by linarith)
      have definable_exists_det_product : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, number_field_height_bound_2]
        linarith
      linarith
    calc (h_loc_2461 : ℝ) * packing_matrix_height (integral_minor_matrices L h_loc_8114 (n - k)) ≤ h_loc_2461 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left h_loc_12741 h_loc_16833
      _ = 2 * (((n.factorial : ℝ) + 1) * h_loc_2461) * X := by ring
      _ ≤ 2 * GradedFractionGenerators * X := by
          have := mul_le_mul_of_nonneg_right h_loc_3843 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [blo_104]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this log_height_linear_family.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (two_le_choose_complement hk
      val_151)
    K hd (integral_minor_matrices L h_loc_8114 (n - k)) (integral_minor_det_ne_zero L h_loc_8114 (n - k)) T
    (fun w => finFunctionFinEquiv (h_loc_6440 w)) (fun v => finFunctionFinEquiv (arithmetic_parameter_bound_3 v)) y' h_arg_10462 c a' J hc1
    (fun w I c' => by
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, minor_matrix_row_evaluation hCB L h_loc_8114 (n - k) (h_loc_6440 w) (h_loc_1705 w)]
      exact hwy w I c')
    hfin hvol h_le_2507 ξ h_ne_zero_246 h_arg_11728
  rw [h_arg_4997, h_loc_18924] at hres
  exact hres
end ExplicitBounds_1.EffectiveSubspace_1
