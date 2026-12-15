module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ResidueConditionMono_M52460
public import P.DivisibleModuliScaleEstimate_M35778
public import P.InvariantFamilyExtension_M19419
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndepCoordRestrict_M21759
public import P.NegMulErrorBoundMono_M85882

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ModularSum_1

theorem neg_mul_error_four_le_five {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    by_contra h_loc_6654
    have hlt : x < 3 := lt_of_not_ge h_loc_6654
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ pol_110 (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have integral_polynomial_hypothesis_of_aux_conditions : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = x * prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [hx, ← Real.rpow_add adj_101]
    norm_num
  have h4 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  nlinarith

theorem exists_uniform_residue_exponent_1 : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (scale_root_certificates θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * hle_112) (ε + o₁ sc),
        s'.y = global_bound_of_projective_image θ s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := prime_power_residue_family_condition.divisible_moduli_scale_estimate
  obtain ⟨coeff_add_2, hca⟩ := prime_power_residue_family_condition.exists_uniform_modulus_threshold
  refine ⟨max cc coeff_add_2, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 θ q' _ hT _ hsup h_loc_8850 bounded_integral_weighted_coeff hqz coordinate_height_bound_one h_loc_5860
    h_loc_2028 hRS submodule_integrality h_mem_2232 h_mem_2319 h_le_2395 h_loc_6987 hU hθ hq' hM1 h_ne_zero_1266 s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_5513 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
  have h_loc_7910 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ pol_110
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_loc_5528 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_loc_17496 : ((cc : ℕ) : ℝ) ≤ ((max cc coeff_add_2 : ℕ) : ℝ) := by exact_mod_cast le_max_left cc coeff_add_2
  have h_le_2304 : ((coeff_add_2 : ℕ) : ℝ) ≤ ((max cc coeff_add_2 : ℕ) : ℝ) := by exact_mod_cast le_max_right cc coeff_add_2
  have eL : (((max cc coeff_add_2 : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc coeff_add_2 : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have h_loc_22077 : 0 ≤ ((max cc coeff_add_2 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_loc_3903
  have h_le_7362 : lo + 30 * Real.log sc.T ≤ U := by linarith
  have h_loc_2491 : lo + ((coeff_add_2 : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right h_le_2304 30) h_loc_3903
    linarith
  have h_loc_21289 : ((coeff_add_2 : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have h_loc_6246 : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (le_max_left cc coeff_add_2)) (Nat.cast_nonneg _)) (hq' α).2.1
  have h_loc_23734 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) coordinate_height_bound_one) h_loc_5860
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have h_loc_10235 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (h_loc_7910 cc)) (h_loc_6246 α)
  have h_loc_5769 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (h_loc_10235 α)).trans (hlq α)
  have h_loc_20791 : ∀ α, (scale_root_certificates θ P α).AffineRelationSystem m k₀ k₁ := affine_relations_scale θ h_loc_8850
  have h_loc_7743 : ∀ α, (scale_root_certificates_1 θ P α).AffineRelationSystem m k₀ k₁ := fun α => affine_relation_min θ (h_loc_8850 α)
  have h_loc_10539 : ∀ α, RootEnumerationCertificate.AffineRelationSystem (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => affine_relations_midpoint θ (h_loc_8850 α)
  have h_lt_799 : ∀ α, (scale_root_certificates θ P α).concatenate_intervals h η = fun j μ => (P α).concatenate_intervals h η j μ - θ := fun α =>
    concatenate_eq_root_weight_sub (P α) h η θ
  have h_loc_8606 : ∀ α, (scale_root_certificates_1 θ P α).concatenate_intervals h η = fun j μ => min ((P α).concatenate_intervals h η j μ) θ := fun α =>
    concatenate_min (P α) h η θ
  have h_loc_1808 := fun α => concatenate_intervals_add_min (P α) h η θ
  have h_exists_138 : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q α) ((scale_root_certificates θ P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ := fun α =>
    (hsup _ (h_loc_20791 α)).2 (q α) (bounded_integral_weighted_coeff α) (hlq α)
  choose h_loc_16897 h_arg_7273 using h_exists_138
  have h_loc_15634 : ∀ α, SquareCornerBounds (global_bound_of_projective_image θ (s.ζ α).toInv_100) (h_loc_16897 α).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
    intro α
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms (h_loc_7910 10)
    obtain ⟨Q, h_ne_zero_368, hQx, h_loc_8283, h_loc_3196⟩ := exists_nat_log_window (lo := lo) hx1
    have : NeZero Q := ⟨h_ne_zero_368.ne'⟩
    have h_loc_16921 : (0 : ℝ) < Q := by exact_mod_cast h_ne_zero_368
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_ne_zero_368) (h_loc_7910 10)
    obtain ⟨Q₂, h_loc_5132, h_arg_6490, h_lt_1235, h_le_68⟩ := exists_nat_log_window (lo := lo) hx2
    have : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
    have h_loc_15667 : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos adj_101 10).ne', Real.log_pow]; push_cast; ring
    have h_le_1420 : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul h_loc_16921.ne' (pow_pos adj_101 10).ne', Real.log_pow]; push_cast; ring
    rw [h_loc_15667] at h_loc_3196
    rw [h_le_1420] at h_le_68
    have h_le_2538 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [h_mem_2319 α]) (by linarith)
      linarith
    have h_le_8270 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_le_6647 : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_8270.trans hU
    have h_loc_20140 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_6647.trans hU
    have fa : Nonempty (w.InvariantPairApproximation sc Q ((P α).concatenate_intervals h η)) := (hsup _ (h_loc_8850 α)).1 Q h_loc_8283 h_le_8270
    have exists_valuation_comparison_family : Nonempty (w.InvariantPairApproximation sc Q fun j μ => min ((P α).concatenate_intervals h η j μ) θ) := by
      rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).1 Q h_loc_8283 h_le_8270
    have fr : Nonempty (w.InvariantPairApproximation sc Q fun j μ => (P α).concatenate_intervals h η j μ - θ) := by
      rw [← h_lt_799 α]; exact (hsup _ (h_loc_20791 α)).1 Q h_loc_8283 h_le_8270
    have siegel_geometry_of_local_bounds : Nonempty (w.InvariantPairApproximation sc Q₂ ((P α).concatenate_intervals h η)) := (hsup _ (h_loc_8850 α)).1 Q₂ h_lt_1235 h_le_6647
    have exists_weighted_evaluation_expansion : Nonempty (w.InvariantPairApproximation sc Q₂ fun j μ => min ((P α).concatenate_intervals h η j μ) θ) := by
      rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).1 Q₂ h_lt_1235 h_le_6647
    have exists_support_pairing : Nonempty (w.InvariantPairApproximation sc Q
        ((1 / 2 : ℝ≥0) • ((P α).concatenate_intervals h η + fun j μ => min ((P α).concatenate_intervals h η j μ) θ))) := by
      rw [← h_loc_1808 α]; exact (hsup _ (h_loc_10539 α)).1 Q h_loc_8283 h_le_8270
    have ch : ∃ h_loc_1150 : ResidueCellEstimate w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).concatenate_intervals h η + fun j μ => min ((P α).concatenate_intervals h η j μ) θ)), prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150 := by
      rw [← h_loc_1808 α]; exact (hsup _ (h_loc_10539 α)).2 (q α) (bounded_integral_weighted_coeff α) (hlq α)
    have valuation_le_of_map_le : ∃ ζ' : ResidueCellEstimate w sc (q' α) (fun j μ => min ((P α).concatenate_intervals h η j μ) θ), prime_power_residue_family_condition.ResidueMomentBounds ζ' := by
      rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).2 (q' α) (hq' α).2.2 (h_loc_5769 α)
    obtain ⟨h_loc_3898, h_mem_1387⟩ : ∃ h_loc_3898 : ResidueCellEstimate w sc (q α) (fun j μ => min ((P α).concatenate_intervals h η j μ) θ), prime_power_residue_family_condition.ResidueMomentBounds h_loc_3898 := by
      rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).2 (q α) (bounded_integral_weighted_coeff α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).concatenate_intervals h η j μ - θ) = b →
        ∀ h_arg_11793 : ResidueCellEstimate w sc (q α) b, prime_power_residue_family_condition.ResidueMomentBounds h_arg_11793 →
          SquareCornerBounds (global_bound_of_projective_image θ (s.ζ α).toInv_100) h_arg_11793.toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
      intro b hb h_arg_11793 h_loc_11328
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).concatenate_intervals h η) (θ := θ)
        hT hθ (hq' α).1 (h_loc_6246 α) hQx h_loc_2990 fa exists_valuation_comparison_family fr valuation_le_of_map_le (Q₂ := Q₂) h_arg_6490 h_loc_20140 siegel_geometry_of_local_bounds exists_weighted_evaluation_expansion exists_support_pairing ch
        (s.good α) h_mem_1387 h_loc_11328
    exact key _ (h_lt_799 α).symm (h_loc_16897 α) (h_arg_7273 α)
  have h_ne_zero_336 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_pos_of_pos adj_101 _
  have h_loc_24654 : Real.sqrt (∑ _α : σ, prime_power_residue_family_condition.neg_mul_error_bound sc 4 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_ne_zero_336.le, mul_comm]
  have co_mul_vec_eq_map_of_real_mul_vec : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ o₁ sc := by
    show prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5
    exact neg_mul_error_bound_mono_1 pol_110 (by norm_num)
  have neg_three_quarters_lt_im : 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ o₁ sc := neg_mul_error_four_le_five hT
  have h_loc_19040 : SquareCornerBounds (global_bound_of_projective_image θ s.y) (Inv_100.wei_100 fun α => (h_loc_16897 α).toInv_100)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := SquareCornerBounds.global_bound_of_projective_image θ s.mab_100 X hX
    have h2 : dist ((global_bound_of_projective_image θ (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X) ((Inv_100.wei_100 fun α => (h_loc_16897 α).toInv_100).Y X) ≤
        prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [projective_image_product_apply θ (fun α => (s.ζ α).toInv_100) X hX, ← h_loc_24654]
      exact (SquareCornerBounds.wei_100 (e := fun _ => prime_power_residue_family_condition.neg_mul_error_bound sc 4) fun α => h_loc_15634 α) X hX
    have h3 := dist_triangle ((global_bound_of_projective_image θ s.y).Y X) ((global_bound_of_projective_image θ (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X)
      ((Inv_100.wei_100 fun α => (h_loc_16897 α).toInv_100).Y X)
    have h4 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right co_mul_vec_eq_map_of_real_mul_vec (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have h_le_373 : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_loc_5528 coordinate_height_bound_one
  have h_le_5922 : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr h_le_373
  have h_loc_1065 : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have h_le_5868 : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [h_loc_1065]; exact log_card_box_le_sq hqz
  have hS₁ := h_loc_2028.power_lower_bound
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) h_loc_2028.inv_scale_le
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_mem_1343 := log_ratio_cost_le hS₁ h_loc_2028.inv_scale_le h_loc_2028.inv_le_one_1 h_le_5922 h_le_5868 h_le_5931
  have h_loc_18083 := log_cost_le_half hS₁ (by linarith) (le_of_eq_of_le h_loc_1065 submodule_integrality)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / hle_112)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [h_loc_2028.bound_refl]
  have log_height_rat_cast_le_1 := invariant_family_error_bound h_loc_2028 θ (h_le_5931.trans (by linarith)) h_le_5922 h_le_5868 hH hR hR' hD s.rat
  have h_loc_14826 : cartier_image_condition (global_bound_of_projective_image θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * hle_112) :=
    cartier_image_condition_mono log_height_rat_cast_le_1 (by linarith) le_rfl (by nlinarith)
  have h_loc_23088 : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q' α) (root_window_weight h η P α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => min (root_window_weight h η P α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => root_window_weight h η P α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) ((1 / 2 : ℝ≥0) • (root_window_weight h η P α + fun m μ => min (root_window_weight h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.InvariantPairApproximation sc (Q' α) ((P α).concatenate_intervals h η)) ∧
      Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => min ((P α).concatenate_intervals h η m μ) θ)) ∧
      Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => (P α).concatenate_intervals h η m μ - θ)) ∧
      Nonempty (w.InvariantPairApproximation sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).concatenate_intervals h η + fun m μ => min ((P α).concatenate_intervals h η m μ) θ)))
    refine ⟨(hsup _ (h_loc_8850 α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).1 (Q' α) h1 h2
    · rw [← h_lt_799 α]; exact (hsup _ (h_loc_20791 α)).1 (Q' α) h1 h2
    · rw [← h_loc_1808 α]; exact (hsup _ (h_loc_10539 α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ResidueCellEstimate w sc n (fun m μ => min (root_window_weight h η P α m μ) θ), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : ResidueCellEstimate w sc n (fun m μ => min ((P α).concatenate_intervals h η m μ) θ), prime_power_residue_family_condition.ResidueMomentBounds ζ
    rw [← h_loc_8606 α]
    exact (hsup _ (h_loc_7743 α)).2 n (h_loc_6987.trans h1) h2
  have h_loc_16431 : (fun α j μ => root_window_weight h η P α j μ - θ) = root_window_weight h η (scale_root_certificates θ P) := by
    funext α
    exact (h_lt_799 α).symm
  have h_loc_18341 : ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates θ P)) (global_bound_of_projective_image θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := root_window_weight h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT h_loc_23734 hU hθ h_loc_2491 h_loc_21289 s.y h_loc_23088 hfc hδ
    rw [h_loc_16431] at h1
    exact residue_condition_mono le_rfl (by linarith) h1
  exact ⟨{ ζ := h_loc_16897, good := h_arg_7273, y := global_bound_of_projective_image θ s.y, rat := h_loc_14826, mab_100 := h_loc_19040 }, rfl, h_loc_18341⟩

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
