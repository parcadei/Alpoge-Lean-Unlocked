module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.ExistsUniformPairApproximationBound_M60352
public import P.BoxResidueShift_M03469
public import P.BoxLeOfAction_M95525
public import P.AffineRelationsMap_M97216
public import P.CardFilteredPolynomialPairs_M48610

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_root_residue_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → RootEnumerationCertificate} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s : ℝ} (θ : ℝ≥0) (u : Inv_100 w (∀ α, ZMod (q α))),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AffineRelationSystem m k₀ k₁) → (∀ α, (P' α).AffineRelationSystem m k₀ k₁) → (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η K α),
      SquareCornerBounds u (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (ε * Real.sqrt (Fintype.card σ))) →
    cartier_image_condition u R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η K) u lo U δ →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (q₁ α) (root_window_weight h η P' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 u (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    SeparatedScaleBounds BasePointFreeForms S₁ hle_112 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ BasePointFreeForms / 10 ^ 9 →
    (∀ h_arg_11155 : ∀ i, ResidueCellEstimate w sc (q₃ i) (root_window_weight h η P i), (∀ i, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_11155 i)) →
        Le shift_right_summand (prime_power_residue_family_condition.invariant_siegel_sum θ qx u) (Inv_100.wei_100 fun i => (h_arg_11155 i).toInv_100)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * int_to_lex_product ((sc.T ^ 9)⁻¹) S +
              prime_power_residue_family_condition.neg_mul_error_bound sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := prime_power_residue_family_condition.exists_uniform_pair_approximation_bound
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s θ u
    hT _ hsup _ h_arg_4101 h_loc_8850 hθ₀ hθ _ h_arg_7491 h_loc_10208 hU hlo _ coordinate_height_bound_one h_mem_2319 bounded_integral_weighted_coeff h_loc_6467 hq₁ h_arg_5885 h_arg_11453 h_ne_zero_406
    _ _ _ _ _ hle orbit_height h_loc_16225 h_arg_4260 _ _ _ _ _ _ h_arg_11155 h_arg_4720
  have h_loc_8039 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_4601 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have form_nonneg_of_mem : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hlo_110 : 4 ≤ c := le_trans (le_max_right _ _) hc
  have h_le_3284 : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, h_arg_14286, h_arg_6781, h_loc_17997, h_arg_6754, h_arg_1467, h_arg_12478⟩ := exists_positive_modulus_factors h_loc_8039 q hlo h_mem_2319
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_arg_14286 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(h_arg_6781 α).ne'⟩
  have h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_arg_1467 α).2.trans hU
  have h_le_3885 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_arg_12478 α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have h_loc_23480 : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx h_ne_zero_1243) hxy
  have h_loc_4636 : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => h_loc_23480 (hpos _).le (hq₁ α)
  have h_loc_9452 : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => h_loc_23480 (hpos _).le (h_arg_11453 α)
  have h_loc_14045 : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ pol_110)) (h_ne_zero_406 α)
  have h_loc_10987 : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast h_loc_17997 α
  have h_loc_1309 : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (h_loc_10987 α)
  have h_loc_16691 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (h_loc_9452 α) (by positivity)).trans (h_loc_1309 α)
  have h_loc_14163 : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (hpos _).le) (h_arg_11453 α)
  have h_le_8668 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have h_le_8706 : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (bounded_integral_weighted_coeff α).trans (Real.log_le_log (hpos _) (h_loc_14045 α))
  have h_le_7815 : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((h_loc_9452 α).trans (h_loc_4636 α))).trans (h_le_8668 α)
  have h_le_3366 : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (h_le_8706 α).trans (Real.log_le_log (hpos _) (h_loc_9452 α))
  have h_le_565 : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (h_loc_4636 α)).trans (h_le_8668 α)
  have h_loc_23363 : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.InvariantPairApproximation sc r fun j μ => g (root_window_weight h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : ResidueCellEstimate w sc r (fun j μ => g (root_window_weight h η P' α j μ)), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (affine_relations_map_1 (h_arg_4101 α) g hg0 hgm hg1)
    rw [concatenate_map _ h η g hg0] at this
    exact this
  have selected_weight_index : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : ResidueCellEstimate w sc r f, prime_power_residue_family_condition.ResidueMomentBounds ζ) → ∃ ζ : ResidueCellEstimate w sc r g, prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    rintro r _ f g rfl hf
    exact hf
  have h_loc_6288 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.InvariantPairApproximation sc r f) → Nonempty (w.InvariantPairApproximation sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have mat_110 : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have WeightedIrreducibilityBounds := h_loc_23363 (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have BasePointFreeForms := h_loc_23363 (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := h_loc_23363 (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using mat_110 x 0 hx zero_le_one)
  have S1 := h_loc_23363 (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => mat_110 x _ hx ((min_le_left _ _).trans hx))
  have paired_coordinate_locus_1 := h_loc_23363 (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => mat_110 x _ hx (tsub_le_self.trans hx))
  have h_loc_24718 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * root_window_weight h η P' α j μ) = (1 / 2 : ℝ≥0) • root_window_weight h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (root_window_weight h η P' α j μ + min (root_window_weight h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (root_window_weight h η P' α + fun m μ => min (root_window_weight h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (root_window_weight h η P' α j μ + (root_window_weight h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (root_window_weight h η P' α + fun m μ => root_window_weight h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have h_loc_17776 : ∀ α, root_window_weight h η P α = fun j μ => root_window_weight h η P' α j μ - θ := fun α => by
    have h_loc_11712 : P α = fun j k => P' α j k - θ := by funext j k; exact (h_arg_7491 α j k).symm
    simp only [root_window_weight]
    rw [h_loc_11712, concatenate_map _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (h_arg_4101 α)).2 (q₁ α) (h_le_3366 α) (h_le_565 α)
  choose h_arg_13010 h_loc_3135 using fun α => (WeightedIrreducibilityBounds α).2 (q₁ α) (h_le_3366 α) (h_le_565 α)
  choose h_arg_11793 h_loc_11328 using fun α => (BasePointFreeForms α).2 (q₁' α) (h_le_8706 α) (h_le_7815 α)
  choose h_arg_8863 h_arg_10171 using fun α => (BasePointFreeForms α).2 (q₁ α) (h_le_3366 α) (h_le_565 α)
  choose h_arg_10522 h_arg_5955 using fun α => selected_weight_index (h_loc_24718 α) ((S0 α).2 (q₁ α) (h_le_3366 α) (h_le_565 α))
  choose h_arg_3883 h_arg_11413 using fun α => selected_weight_index (heq1 α) ((S1 α).2 (q₁ α) (h_le_3366 α) (h_le_565 α))
  choose h_arg_11529 h_arg_12076 using fun α => selected_weight_index (heq2 α) ((paired_coordinate_locus_1 α).2 (q₁ α) (h_le_3366 α) (h_le_565 α))
  have h_loc_19040 := prime_power_residue_family_condition.ultrascale_profile_estimate_1 (Q := Q₀) (a := root_window_weight h η P') hθ₀ hθ hT hn ζ h_arg_13010 h_arg_11793 h_arg_8863
    hζ h_loc_3135 h_loc_11328 h_arg_10171
    h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076 h_loc_14163 h_loc_1309 h_le_32
    (fun α => ⟨(hsup (P' α) (h_arg_4101 α)).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2,
      (WeightedIrreducibilityBounds α).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2, (BasePointFreeForms α).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2⟩)
    (fun α => ⟨h_loc_6288 (h_loc_24718 α) ((S0 α).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2),
      h_loc_6288 (heq1 α) ((S1 α).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2),
      h_loc_6288 (heq2 α) ((paired_coordinate_locus_1 α).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2)⟩)
    Q₂ h_arg_6754 h_le_3885 (fun α => (WeightedIrreducibilityBounds α).1 (Q₂ α) (h_arg_12478 α).1 (h_arg_12478 α).2)
  have nonvanishing_on_closed_ball_of_frequently : ∀ α,
      Le (prime_power_residue_family_condition.residue_shift_2 (q₁' α) (q₃ α)) (h_arg_11793 α).toInv_100 (h_arg_11155 α).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := fun α =>
    hcc (a := fun m μ => root_window_weight h η P' α m μ - θ) (b := root_window_weight h η P α)
      (fun m μ => (congrFun (congrFun (h_loc_17776 α) m) μ).ge)
      ((BasePointFreeForms α).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2).some
      ((hsup (P α) (h_loc_8850 α)).1 (Q₀ α) (h_arg_1467 α).1 (h_arg_1467 α).2).some
      ((BasePointFreeForms α).1 (Q₂ α) (h_arg_12478 α).1 (h_arg_12478 α).2).some (h_loc_11328 α) (h_arg_4720 α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 h_le_3284) (hpos _).le) (h_ne_zero_406 α))
      (h_loc_16691 α) (h_arg_6754 α) (h_le_3885 α) (h_le_32 α) hT
  have hpi := FiniteIndexData.weighted_product_estimate_1 (act := fun α => prime_power_residue_family_condition.residue_shift_2 (q₁' α) (q₃ α)) (F := fun α => (h_arg_11793 α).toInv_100)
    (G := fun α => (h_arg_11155 α).toInv_100) (δ := fun _ => prime_power_residue_family_condition.neg_mul_error_bound sc 2) nonvanishing_on_closed_ball_of_frequently
  have height_bound_scaled_monomial := box_le_of_action (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) hpi
  have h1 := prime_power_residue_family_condition.siegel_family_residue_shift_estimate (q' := qx) (q₁' := q₁') θ u (Inv_100.wei_100 fun α => (ζ α).toInv_100)
    (hle ζ hζ) orbit_height hT hn hq₁ h_arg_5885 h_arg_11453
  have h2 := FiniteIndexData.le_of_square_corner_bounds h1 h_loc_19040
  have h3 := FiniteIndexData.family_le_reindex h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := FiniteIndexData.analytic_matrix_bounds_map_1
    (FiniteIndexData.uniform_fibers_of_equiv (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (prime_power_residue_family_condition.analytic_matrix_bounds_map hθ orbit_height h_loc_16225 h_arg_4260)
  have h_le_4907 : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have integral_base_eq : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [mul_inv_le_iff₀ integral_base_eq, one_mul]
    linarith
  have h_loc_7464 : ∀ d, Function.Bijective fun a => shift_right_summand (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [shift_right_summand] using this
      | inr i => exact add_right_cancel (by simpa [shift_right_summand] using this)
  refine FiniteIndexData.family_le_mono (FiniteIndexData.shift_box_relation_comp (h_arg_9646 := shift_right_summand) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 height_bound_scaled_monomial h_loc_7464 h_le_4907 hτ1 ?_ hM) ?_
  · have h_loc_3012 : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have h_loc_18314 :=
        card_filtered_polynomial_pairs (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ integral_base_eq]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 hlo_110) (hpos _).le) (h_ne_zero_406 i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast h_loc_18314
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [shift_right_summand, prime_power_residue_family_condition.residue_box_pair_transform, combine_residue_families_1, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              prime_power_residue_family_condition.residue_box_pair_transform, Equiv.coe_fn_mk, shift_right_summand, combine_residue_families_1, ZMod.natCast_val, prime_power_residue_family_condition.residue_shift_2]
            simp only [← ZMod.natCast_val]
            rw [zmod_val_add_int_cast _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => h_loc_3012 i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul form_nonneg_of_mem,
        Real.sqrt_sq (by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity), mul_comm]
    apply le_of_eq
    simp only [prime_power_residue_family_condition.rational_ultrascale_residue_scale]
    rw [hsq]
    ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses
