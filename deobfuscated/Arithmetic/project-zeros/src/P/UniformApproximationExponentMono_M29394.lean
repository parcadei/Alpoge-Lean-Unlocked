module
public import P.ConeSumLeAdd_M91343
public import P.MaskedCoefficientPrimeFamily_M47754
public import P.ObservableRelationCombine_M20625
public import P.UniformTraceLiftBound_M42952
public import P.DistEqCoordinateDist_M25890

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis ModularSum

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → ValuativeRankOneBounds g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem exists_bound_of_loc {C : characteristic_locus → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.finite_range_of_map_mem_finset.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem uniform_approximation_exponent_mono {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (h_le_2234 : L ≤ L') : exists_uniform_approximation_exponent τ L ≤ exists_uniform_approximation_exponent τ' L' := by
  unfold exists_uniform_approximation_exponent
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h h_le_2234 hL (by linarith)]

private theorem prime_power_window_embedding_separation {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (h_le_7061 : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (h_mem_2487 : T ^ 41 ≤ Ω) (h_loc_5011 : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have hlo_139 : 0 < T ^ 40 := pow_pos adj_101 40
  have h_loc_10309 : T ^ 41 = T * T ^ 40 := by ring
  have h_ne_zero_348 : 0 < Ω := lt_of_lt_of_le (pow_pos adj_101 41) h_mem_2487
  have hD0 : 0 < D := by nlinarith [pow_pos adj_101 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ hlo_139]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [h_loc_10309]
      have h_loc_22298 : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hlo_139]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [h_loc_10309]; nlinarith [mul_pos h_ne_zero_348 hlo_139]
    linarith
  have spe_100 : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_ne_zero_348, inv_mul_eq_div, le_div_iff₀ hlo_139]
    rw [h_loc_10309] at h_mem_2487
    nlinarith
  linarith

theorem prime_family_scale_bound_1 (ST : GaloisApproximationFamily w sc g S hi q J P s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (h_loc_5753 : ∀ α, 1 ≤ Ω α) (h_mem_2487 : ∀ α, sc.T ^ 41 ≤ Ω α) (h_loc_5011 : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (wed_100 : ∀ α, Real.log (v α) ≤ z)
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (G : characteristic_locus → ST.invariant_pair_family)
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (X'' : characteristic_locus → ∀ α, ZMod (q α))
    (hU : siegel_uniformization_1 (exi_114 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.invariant_approximation_element J fun α ω => X ω α)
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          galois_family_element ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.ultrascale.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.invariant_approximation_element J fun α ω => X ω α)
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ galois_family_element ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have dedekind_valuation : siegel_uniformization_1 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU
  have hG : siegel_uniformization_1 G := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hU
  have h_loc_1831 : ∀ α, siegel_uniformization_1 (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1
      (((joint_iff_marginals_and_independence (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp dedekind_valuation).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_le_5808 : siegel_uniformization_1 fun ω α => X ω α := by
    have h2 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv dedekind_valuation e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        exi_114 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, exi_114, hX]
    rw [h3] at h2
    exact Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h2
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun ω => X ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => X ω α)).mp h_le_5808).1 α
  have h_le_1258 := fun α => uniform_trace_lift_bound (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (h_loc_5753 α) (h_loc_1831 α)
  choose C Y' hCf h_loc_17455 h_loc_13878 h_arg_460 h_loc_3972 cf cg hcf hcg using h_le_1258
  have h_loc_7198 : ∀ α, Loc (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (h_loc_1831 α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => exists_bound_of_loc ((h_loc_7198 α).smooth_curve_pair_function (hCf α))
  choose M hM using hM
  let ChainMatrixConditions : ∀ α, characteristic_locus → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have h_loc_12429 : ∀ α, observable_relation (ChainMatrixConditions α) (C α) := fun α ω ω' h => Fin.ext h
  have h_le_3758 : ∀ α, observable_relation (C α) (ChainMatrixConditions α) := fun α ω ω' h => congrArg Fin.val h
  have h_loc_10908 : ∀ α, observable_relation (ChainMatrixConditions α) (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => h_loc_12429 α ω ω' (hCf α ω ω' h)
  let restricted_exponent_type : ∀ α, characteristic_locus → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have h_loc_24037 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    prime_power_window_embedding_separation hT (by exact_mod_cast P.prop.one_lt.le) hP (h_loc_24037.trans ST.scale_pow_le_2)
      (Nat.cast_pos.mpr (NeZero.pos _)) (h_mem_2487 α) (h_loc_5011 α) (ST.scale_mul_degree_le α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hlt_101 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_ne_zero_248 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.scale_mul_degree_le α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_le_3732 : (1 : ℝ) ≤ ST.h := h_loc_24037.trans ST.scale_pow_le_2
    have h_loc_10309 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 h_le_3732
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 h_loc_10309
      nlinarith [hlt_101 α]
    linarith
  have hle_124 : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have exh_100 : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (hlt_101 α) (h_ne_zero_248 α)
    linarith [hq α]
  have hφ : ∀ α, dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun ω => X'' ω α) (ChainMatrixConditions α)))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (restricted_exponent_type α) (Y' α))) ≤ 2 * exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun ω => X'' ω α) (ChainMatrixConditions α)) =
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun ω => X'' ω α) (C α)) :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => by
          simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h_loc_12429 α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [exi_114, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h_le_3758 α ω ω' h.2⟩)
    have e2 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (restricted_exponent_type α) (Y' α)) =
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => by
          simp only [exi_114, restricted_exponent_type, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [exi_114, restricted_exponent_type, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := observable_relation_trace_factor w.A.toNormalizedMeasureAction (h_loc_1831 α) (C α) (Y' α) (hCf α) (h_loc_13878 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (uniform_approximation_exponent_mono (by positivity) (hτ α) hτ2 (hle_124 α) (exh_100 α)) (by norm_num))
  have h_loc_3505 : w.invariant_approximation_element ST.invariant_pair_approx (fun α ω => X ω α) = w.invariant_approximation_element J (fun α ω => X ω α) := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, ST.local_section_operator_identity]
  have h_loc_15314 : w.weighted_approximation_family J (fun _ => 1) (fun α ω => X ω α) = w.invariant_approximation_element J (fun α ω => X ω α) := by
    simp only [FlatUltrafilterModel.weighted_approximation_family, FlatUltrafilterModel.invariant_approximation_element, one_smul]
  have hy0 : (w.invariant_approximation_element J (fun α ω => X ω α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_15314 ▸ w.invariant_approximation_mem_polar_cone J (fun _ => 1) h_le_5808
  have hy : bou_100 (fun ω α => X ω α) (w.invariant_approximation_element J (fun α ω => X ω α)) := h_loc_15314 ▸ w.bounded_parameters_of_uniformization J (fun _ => 1) h_le_5808
  have h_loc_6445 : isi_100 (w.invariant_approximation_element J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    galois_scale_weight_estimate ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => X ω α) h_le_5808
  have h_le_1001 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.ultrascale.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.ultrascale.e * sc.T) ≤
      matrix_family_bilinear_form (w.invariant_approximation_element J (fun α ω => X ω α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (ChainMatrixConditions α)) := by
    intro α
    have h_loc_20694 : Loc (ChainMatrixConditions α) := (h_loc_7198 α).smooth_curve_pair_function (h_loc_10908 α)
    have hH : H (ChainMatrixConditions α) ≤ ST.ultrascale.T := by
      have a1 := entropy_le_of_observable (h_loc_7198 α) (h_loc_10908 α)
      have a2 := (h_loc_1831 α).H
      rw [a2] at a1
      rw [ST.doubled_scale_spec.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (h_mem_1226 α).ne' (hlt_101 α).ne'] at a1
      linarith [exh_100 α]
    have := w.localized_filtration_lower_bound ST.invariant_pair_approx (fun α ω => X ω α) h_loc_2770 (ChainMatrixConditions α) h_loc_20694 hH
    rw [h_loc_3505, ST.doubled_scale_spec.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (galois_family_polar_and_bounded ST s₀).2 G hG
  have hI : masked_coefficient_condition_1 w.A := fun ℓ x x' hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have h_loc_9542 : ∀ α, Indep (ChainMatrixConditions α) (fun ω => X'' ω α) := fun α =>
    (h_loc_17455 α).mono (h_loc_12429 α) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _)
  have hXY : ∀ α, siegel_uniformization_1 (exi_114 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact h_loc_3972 α
  have h_loc_5549 : ∀ α, observable_relation (exi_114 (fun ω => X ω α) (Y' α)) (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], h_loc_13878 α ω ω' ?_⟩
    simp only [exi_114, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_loc_5191 : ∀ α, observable_relation (exi_114 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (exi_114 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := h_arg_460 α ω ω' (by
      simp only [exi_114, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have h_le_6567 : ∀ α, observable_relation (restricted_exponent_type α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [restricted_exponent_type] at h ⊢
    simp only [h]
  have key := masked_coefficient_prime_family hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) ChainMatrixConditions restricted_exponent_type G hU h_loc_10908 h_loc_9542 hXY h_loc_5549 h_loc_5191 h_le_6567 hφ hy0 hy h_le_1001 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have h_loc_6512 : exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => exi_114 (restricted_exponent_type α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold exists_iterate_close_to_constant
    congr 1; funext α; congr 1
    exact valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [exi_114, restricted_exponent_type, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [exi_114, restricted_exponent_type, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [h_loc_6512] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_loc_6445 hK
  linarith

end com_125
