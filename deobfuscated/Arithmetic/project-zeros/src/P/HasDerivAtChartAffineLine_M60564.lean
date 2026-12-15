module

public import P.SquareCornerBounds_M67794
public import P.FlatMatrixEstimateOfDetOne_M14337
public import P.PrimePowerUniformizationEstimate_M82046
public import P.NonnegativeFamilyBoundSum_M69900
public import P.DistNnrealSmul_M46865
public import P.ResidueEmbeddingEqCast_M49835
public import P.GeneratedAlgebraLocalBound_M70593
public import P.NonnegativeFamilyBoundSmul_M33010
public import P.FinThreeCastInjective_M13603
public import P.FiniteUnionLeSum_M19182
public import P.NonnegativeFamilyBoundZero_M66618
public import P.IsRatSmul_M97998

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem has_100 (w₀ : FlatUltrafilterModel L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (ind_103 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : FlatUltrafilterModel L, w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds →
    ∀ {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ}, w.UltrafilterScale ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, NumberFieldApproximationData ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], ContainsSpecialLinear_1 ω S n q₂ →
    w.EncodingSizeBounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)),
      siegel_uniformization_1 (fun o i => E i o) → isi_100 (galois_residue_profile w P n (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      SquareCornerBounds w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      SquareCornerBounds w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • indexed_sign_order (n := k) f h η r h β i) (fun P _ => w.pow_100 P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, h_le_1863, hC₁⟩ := ArithmeticMatrixMeasure.eventually_prime_progression_bound ind_103
  obtain ⟨finite_place_sum, hHs⟩ := GaloisAction_10.house_galois_smul_le ϖ
  obtain ⟨FilteredCoefficientConditions, h_loc_14170, mem_of_coeff_mem⟩ := valuation_matrix_subring.eval_at_active_index w₀.toMaskedCoefficientBounds 3 3 finite_place_sum
  have hCf : 4 * FilteredCoefficientConditions + 1 ≤ max C₁ (4 * FilteredCoefficientConditions + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * FilteredCoefficientConditions + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg h_le_822 n N k M r f h η c₀ hc₀ h_loc_8933 hcard h_loc_13194 β₀ h_mem_156 h_loc_24376 h_le_6588 q₂ _ h_loc_15676 h_loc_15316 R B e δ ν
    hR1 hRS h_lt_646 he0 he1 prime_bound_le h_le_3439 h_loc_5653 hν h_loc_19040 τ
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have h_loc_22808 : S ^ 50 ≤ G := hreg.1.2.1
  have h_le_4697 : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ S := hreg.2.2
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := le_trans (by norm_num) w.radial_contraction.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_4485 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have h_le_5343 : S ≤ G := h_le_4485.trans h_loc_22808
  have h_le_50 : (100 : ℝ) ≤ G := h_loc_2220.trans h_le_5343
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h_le_5340 : w.extension_set_of_finset ≤ S := (le_self_pow₀ h_ne_85 (by norm_num)).trans extension_size_le
  have h_le_3474 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have h_le_3732 : (1 : ℝ) ≤ h := h_mem_156.2.2.2.2.2.2.1
  have h_le_1161 : 0 < h := by linarith
  have hn1 : 1 ≤ n := h_mem_156.2.2.1
  have h_loc_7378 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_loc_18219 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_loc_8933
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_loc_2220
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg h_le_1161.le h_loc_7378.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg h_loc_7378.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, h_le_1161.le⟩ with ha
  have trace_bound_of_entry_bounds : (t : ℝ) = h / c₀ := rfl
  have h_loc_1437 : (t' : ℝ) = c₀ / (3 * h) := rfl
  have ball_subset_of_local_bounds : (a : ℝ) = h := rfl
  have h_lt_942 : 0 < a := NNReal.coe_pos.mp h_le_1161
  have h_loc_17323 : t * c₀ = a := NNReal.eq (by push_cast [trace_bound_of_entry_bounds, ball_subset_of_local_bounds]; field_simp)
  have h_loc_6430 : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [h_loc_1437, ball_subset_of_local_bounds]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [trace_bound_of_entry_bounds, h_loc_1437]; field_simp; try ring
  have h_loc_19600 : h ≤ (t : ℝ) := by rw [trace_bound_of_entry_bounds]; exact le_div_self h_le_1161.le h_loc_7378 h_loc_18219
  have h_loc_9374 : (100 : ℝ) ≤ S ^ 12 := le_trans h_loc_2220 (le_self_pow₀ hS1 (by norm_num))
  have height_pair_one : (2 : ℝ) ≤ t := by linarith
  have h_le_4013 : (t : ℝ) ≤ G := h_le_6588
  have h_loc_17961 : (t' : ℝ) ≤ 1 / 3 := by
    rw [h_loc_1437, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z int_109
  have h_loc_759 : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.prime_power_approximation_1 P n (local_component_lifting S) (E P) fun ν => w.conjugate_integer_family 1 (Z ν)) →
          PadicPointProximity w ω y (fun P => galois_residue_profile w P n (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    h_loc_19040 ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z int_109
  choose y hyR h_loc_14410 using h_loc_759
  have h_loc_1940 : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n (local_component_lifting S) E fun ν => w.conjugate_integer_family 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.GermExpressionBound := hIn hP
    have h_loc_10351 : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := h_loc_15676 P hP
    have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h_loc_21846 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_loc_22811 : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right h_ne_zero_1186 h_loc_21846) h_loc_10351
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast h_loc_22811
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.card_domain_le_bound.trans h_le_5340
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ local_component_lifting S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have h_le_2887 : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd h_ne_zero_1186
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right h_le_2887 h_ne_zero_1186
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left h_loc_10351 (by positivity)
    obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert int_109)
    exact ⟨E, by convert AdelicResidues.prime_power_approximation_mono w hE hlo_101⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (h_loc_1940 P hP).choose else fun _ _ => 0
  have h_loc_16118 : ∀ P ∈ ω.S, w.prime_power_approximation_1 P n (local_component_lifting S) (E₀ P) fun ν => w.conjugate_integer_family 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (h_loc_1940 P hP).choose_spec
  have h_loc_6445 : ∀ v, isi_100 (y v) ≤ ν + 3 * e + δ := fun v =>
    ArithmeticMatrixMeasure.generated_algebra_local_bound w hIn (hyR v) (h_loc_14410 v E₀ h_loc_16118) hδ1 (fun P hP => hν P hP _ _ (by convert (h_loc_16118 P hP).1))
  let exists_factorial_unit_threshold_of_std : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := GaloisAction_10.projective_point_matrix
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * (τ • ϖ) + exists_factorial_unit_threshold_of_std v 0 1 ≠ 0 := GaloisAction_10.projective_first_row_ne_zero (ind_103 τ)
  have h_loc_23753 : valuation_matrix_subring.finite_place_size_condition w.toMaskedCoefficientBounds 3 3 finite_place_sum FilteredCoefficientConditions := by rw [hw]; exact mem_of_coeff_mem
  have lift_compatibility_1 : (100 : ℝ) ≤ G ^ 3 := le_trans h_le_50 (le_self_pow₀ continuous_matrix_eq (by norm_num))
  have h_loc_22470 : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) h_loc_22808)
  have h_le_6537 : (t : ℝ) * R ≤ G * G := mul_le_mul h_le_4013 h_loc_22470 (by linarith) (by linarith)
  have h_le_5658 : 9 ≤ G * G := by nlinarith
  have h_le_1529 : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have h_loc_9423 : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left h_lt_646 t.2) (mul_le_mul_of_nonneg_right h_le_4013 (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have h_loc_22379 : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) h_le_4697
  have h_le_2791 : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have h_le_8234 : w.extension_set_of_finset ≤ G ^ 3 := by linarith [le_self_pow₀ continuous_matrix_eq (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, h_loc_22551⟩ := ArithmeticMatrixMeasure.flat_matrix_estimate_of_det_one w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    h_le_8234 (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) exists_factorial_unit_threshold_of_std GaloisAction_10.projective_point_det_ne_zero GaloisAction_10.projective_matrices_pairwise_distinct GaloisAction_10.projective_entry_house_le (by norm_num) h_le_2791 (τ • ϖ)
    (hHs τ) hoff h_loc_14170 h_loc_23753 (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.is_rat_smul (hyR v) t) (by positivity) hρ hBs h_loc_22379
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.is_rat_smul hx t'
    refine ArithmeticMeasure_6.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set ChainMatrixConditions := max C₁ (4 * FilteredCoefficientConditions + 1) + 8 with h_arg_623
      have h_le_1090 : FilteredCoefficientConditions ≤ ChainMatrixConditions := by linarith
      have h_le_833 : 8 / 3 * FilteredCoefficientConditions ≤ ChainMatrixConditions := by linarith
      have h_loc_24386 : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have aeval_smul_of_homogeneous_2 : ∀ v, isi_100 (t • y v) = (t : ℝ) * isi_100 (y v) := fun v => by
        have h1 := ArithmeticMatrixMeasure.dist_nnreal_smul (y v) 0 t
        first
          | rw [MetricCone.smul_zero_1] at h1
          | rw [_root_.smul_zero_1] at h1
        exact h1
      have h_loc_5629 : ∀ v, (isi_100 (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [aeval_smul_of_homogeneous_2]
        have h0 : 0 ≤ isi_100 (y v) := dist_nonneg
        have h1 := h_loc_6445 v
        have h2 : (t : ℝ) * isi_100 (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * isi_100 (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h_loc_4651 : ∑ v : Fin 3, (isi_100 ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [h_loc_5629 0, h_loc_5629 1, h_loc_5629 2]
      have h_loc_15296 : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul height_pair_one hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have exh_100 : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right h_loc_15296 (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have hle_124 : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have coefficient_linear_map_3 : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) exh_100 hle_124 (by positivity)
      have h_loc_16756 : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [h_loc_16756]
      have hA := mul_le_mul_of_nonneg_left h_loc_4651 h_loc_14170
      have hA' := mul_le_mul_of_nonneg_left coefficient_linear_map_3 h_loc_14170
      have exists_square_parameter_configuration : (t' : ℝ) * (3 * (t * B) + FilteredCoefficientConditions * ∑ v : Fin 3, (isi_100 ((fun v => t • y v) v) + 2) ^ 2 +
          FilteredCoefficientConditions * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + FilteredCoefficientConditions * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            FilteredCoefficientConditions * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + FilteredCoefficientConditions * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            FilteredCoefficientConditions * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + FilteredCoefficientConditions * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * FilteredCoefficientConditions * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + FilteredCoefficientConditions * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            FilteredCoefficientConditions * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (FilteredCoefficientConditions * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (FilteredCoefficientConditions * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have finite_prime_condition_of_max_valuation_diff : 2 * h * R / c₀ = 2 * t * R := by rw [trace_bound_of_entry_bounds]; ring
      rw [finite_prime_condition_of_max_valuation_diff, ← trace_bound_of_entry_bounds]
      have h_loc_12726 : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right h_le_1090 (mul_nonneg t.2 h_loc_24386)
      have nor_101 := mul_le_mul_of_nonneg_right h_le_833 (mul_nonneg (by linarith : (0 : ℝ) ≤ R) h_loc_12726)
      beta_reduce at exists_square_parameter_configuration
      have hfin : B + FilteredCoefficientConditions * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * FilteredCoefficientConditions * (R * Real.log (2 * t * R)) ≤
          B + ChainMatrixConditions * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have h_ne_zero_1003 : FilteredCoefficientConditions * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ ChainMatrixConditions * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have h_le_6513 : 8 / 3 * FilteredCoefficientConditions * (R * Real.log (2 * (t : ℝ) * R)) ≤ ChainMatrixConditions * (R * Real.log (2 * (t : ℝ) * R)) := nor_101
        linarith only [h_ne_zero_1003, h_le_6513]
      exact (exists_square_parameter_configuration.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => h_loc_14410 v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have h_le_2288 : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h_loc_2220 hS0.le
      linarith
    have h_loc_5180 : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [h_loc_1437]
      have h_mem_621 := mul_le_mul_of_nonneg_right h_loc_18219 hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have h_le_7735 : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := h_loc_22808
        _ ≤ G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    have h_le_5715 : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.sum_fiber_eq_sum_sigma]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_loc_22551 (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, h_ne_zero_368⟩, h_loc_3705⟩, h_le_3344⟩
      beta_reduce
      have hP' : P ∈ w.GermExpressionBound := hIn hP
      have h_le_5985 := h_le_822 P hP
      have h_le_8669 := le_max_right C₁ (4 * FilteredCoefficientConditions + 1)
      have h_loc_3092 := le_max_left C₁ (4 * FilteredCoefficientConditions + 1)
      have h_loc_14965 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have h_le_1176 : 7 ≤ (P : ℕ) := by exact_mod_cast h_loc_14965
      have h_le_1229 : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : siegel_uniformization_1 (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := h_loc_13194 P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, nonnegative_function_family_bound n (coordinate_weight_family f h η β) := fun β => ArithmeticMatrixMeasure.coordinate_weight_family_bound h_mem_156 β
      have hc : ∀ β : Fin N × Fin k × Fin M, nonnegative_function_family_bound n (local_weight_1 (n := k) f h η β.1) :=
        fun β => ArithmeticMatrixMeasure.local_weight_nonnegative_1 h_mem_156 β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, coordinate_weight_family f h η β j μ ≠ 0 →
          μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ eva_108 => ArithmeticMatrixMeasure.coordinate_weight_support_2 w.exists_int_of_linear_tests h_mem_156 hP β j μ eva_108
      have h_loc_16304 : ∀ (β : Fin N × Fin k × Fin M) j μ, coordinate_weight_family f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ eva_108 => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ eva_108
          rw [ball_subset_of_local_bounds] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => galois_residue_profile w P n (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), nonnegative_function_family_bound n (c₀ • local_section_transform_1 (n := k) f h η r β i) :=
        fun β i => ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (ArithmeticMatrixMeasure.sign_order_family_bound (hb β) (hc β) i) c₀
      have h_loc_8222 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          nonnegative_function_family_bound n ((a • sign_order_of_bounds r (coordinate_weight_family f h η β) (local_weight_1 (n := k) f h η β.1)) i) :=
        fun β i => ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (ArithmeticMatrixMeasure.sign_order_family_bound (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, galois_residue_profile w P n (fun β i => (a • sign_order_of_bounds r (coordinate_weight_family f h η β) (local_weight_1 (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = galois_residue_profile w P n (fun β i => t • (c₀ • local_section_transform_1 (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (ArithmeticMatrixMeasure.residue_family_weight_bound w P h_le_1176 n (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← h_loc_17323, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (prime_field_alg_closure P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))
      have hnd : Function.Injective nd := GaloisAction_10.fin_three_cast_injective_1 (P : ℕ) (by omega)
      have h_loc_9855 : ∀ v, w.ι P hP' (exists_factorial_unit_threshold_of_std v 0 0) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).1 + w.ι P hP' (exists_factorial_unit_threshold_of_std v 0 1) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).2 = 0 := by
        intro v
        simp [exists_factorial_unit_threshold_of_std, GaloisAction_10.projective_point_matrix, nd, weighted_atlas_transform.field_range_le_of_ratios_generate, map_intCast]
      let s : OnePoint (prime_field_alg_closure P) := ((((w.pow_100 P n (τ • ϖ)).val : ℕ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, wed_100⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) = (((w.pow_100 P n (τ • ϖ)).val : ℕ) : prime_field_alg_closure P) :=
          OnePoint.coe_injective wed_100
        rw [← ArithmeticMatrixMeasure.residue_embedding_eq_cast w hP' hn1] at h1
        have h_ne_zero_17 := v.isLt
        exact hC₁ w P hP' h_le_1229 τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have exists_ad_nilpotent_eigenvector_of_row_pairings : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : weighted_atlas_transform.field_range_le_of_ratios_generate s = ((((w.pow_100 P n (τ • ϖ)).val : ℕ) : prime_field_alg_closure P), 1) := by simp [s, weighted_atlas_transform.field_range_le_of_ratios_generate]
        rw [e1, ArithmeticMatrixMeasure.residue_embedding_eq_cast w hP' hn1, one_mul]
      let z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have bounded_specialize_integer_variables : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have h_loc_994 := ArithmeticMatrixMeasure.prime_power_uniformization_estimate_1 w P h_le_1176 hn1 hrp (E P) (by convert hU) h_lt_942 (fun β => coordinate_weight_family f h η β)
        (fun β => local_weight_1 (n := k) f h η β.1) hb hc (fun β j μ => ArithmeticMatrixMeasure.coordinate_weight_binary f h η β j μ) hbs
        (fun β j μ => ArithmeticMatrixMeasure.coordinate_weight_add_local h_mem_156 β j μ) z (fun v => (bounded_specialize_integer_variables v).trans (hT' v).symm)
        (w.pow_100 P n (τ • ϖ))
      have hH : finite_point_modification (P : ℕ) (Finset.univ.image nd) z s = galois_residue_profile w P n
          (fun β i => ((3 * a) • sign_order_of_profiles r (a : ℝ) (coordinate_weight_family f h η β) (local_weight_1 (n := k) f h η β.1)) i)
          (fun _ => w.pow_100 P n (τ • ϖ)) (E P) := h_loc_994
      have h_loc_5527 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          nonnegative_function_family_bound n (((3 * a) • sign_order_of_profiles r (a : ℝ) (coordinate_weight_family f h η β) (local_weight_1 (n := k) f h η β.1)) i) :=
        fun β i => ArithmeticMatrixMeasure.nonnegative_family_bound_smul_4 (ArithmeticMatrixMeasure.sign_order_profile_nonnegative_bound h_le_1161 (hb β) (hc β) (h_loc_16304 β) i) (3 * a)
      have h_loc_176 : galois_residue_profile w P n (fun β i => c₀ • indexed_sign_order (n := k) f h η r h β i) (fun _ => w.pow_100 P n (τ • ϖ)) (E P) =
          t' • galois_residue_profile w P n (fun β i => ((3 * a) • sign_order_of_profiles r (a : ℝ) (coordinate_weight_family f h η β) (local_weight_1 (n := k) f h η β.1)) i)
            (fun _ => w.pow_100 P n (τ • ϖ)) (E P) := by
        rw [← ArithmeticMatrixMeasure.residue_family_weight_bound w P h_le_1176 n
          (fun β i => ((3 * a) • sign_order_of_profiles r (a : ℝ) (coordinate_weight_family f h η β) (local_weight_1 (n := k) f h η β.1)) i) h_loc_5527 t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← h_loc_6430, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun v => by
        rw [bounded_specialize_integer_variables v, ← hT' v]
        exact ArithmeticMatrixMeasure.galois_coordinate_transform w P h_le_1176 n _ h_loc_8222 _ (E P) (by convert hU)
      have h_loc_17015 : ∀ v, dist (w.dist_le_of_rare_residue_error P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.dist_le_of_rare_residue_error P (y v)) (T v) := fun v => by
        rw [bounded_specialize_integer_variables v, w.residue_algebra_map_mul, ArithmeticMatrixMeasure.dist_nnreal_smul]
      have hQx := hQ hP' nd hnd h_loc_9855 s hs exists_ad_nilpotent_eigenvector_of_row_pairings z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, h_loc_17015] at hQx
      have hD : dist (w.dist_le_of_rare_residue_error P x) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left h_ne_zero_368 (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left h_loc_3705 (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left h_le_3344 (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [h_loc_176, w.residue_algebra_map_mul, ArithmeticMatrixMeasure.dist_nnreal_smul, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') h_le_5715
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
