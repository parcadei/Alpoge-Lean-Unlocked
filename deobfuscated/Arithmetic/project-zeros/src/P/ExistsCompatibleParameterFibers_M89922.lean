module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SmoothHomogeneousPresentation_M40442
public import P.RankOneMeasureComparison_M91997
public import P.PrimeIntervalExponentialBound_M70164
public import P.SiegelProjectionBound_M30320
public import P.CoprimeUltrascaleEstimate_M41127
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumCharacterCongr_M50030
public import P.BinEntropyLeThreeSqrt_M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory


private theorem dist_sum_le_sum_dist {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private def prod_pi_equiv_pi_prod {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem invariant_pair_comparison (w : com_125.FlatUltrafilterModel) {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (s α)) (J₂ : ∀ α, w.InvariantPairApproximation sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : characteristic_locus → ∀ α, ZMod (Q α)} {X : characteristic_locus → Γ} {D : characteristic_locus → ∀ α, ZMod (Q₂ α)}
    (hU : siegel_uniformization_1 fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {valuation_range : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ valuation_range)
    (matrix_submodule_condition_23 : ∀ α, valuation_range / Q α ≤ 1 / 8) :
    dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
      ((Inv_100.wei_100 fun α => (J₂ α).toEquivariantApproximation.toInv_100).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤
      ∑ α, (70 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (valuation_range / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : characteristic_locus → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with h_arg_13208
  have h_loc_19312 : siegel_uniformization_1 (exi_114 B (exi_114 X D)) := hU
  have h_loc_7288 : siegel_uniformization_1 (exi_114 V (exi_114 X D)) := by
    have := siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_19312 (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, h_arg_2823⟩ := (uniform_pair_iff).1 h_loc_7288
  obtain ⟨hX, hD, h_loc_2139⟩ := (uniform_pair_iff).1 hXD
  have h_loc_428 : Indep V D := h_arg_2823.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.2)
  have h_loc_10553 : siegel_uniformization_1 (exi_114 V D) := (uniform_pair_iff).2 ⟨hV, hD, h_loc_428⟩
  have h_loc_11788 : siegel_uniformization_1 fun ω α => (V ω α, D ω α) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_10553 (prod_pi_equiv_pi_prod (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨h_arg_14206, h_arg_4563⟩ := (joint_iff_marginals_and_independence (E := fun α ω => (V ω α, D ω α))).1 h_loc_11788
  have h_loc_21258 : ∀ α, siegel_uniformization_1 fun ω => V ω α := fun α => ((uniform_pair_iff).1 (h_arg_14206 α)).1
  have h_loc_5176 : ∀ α, siegel_uniformization_1 fun ω => D ω α := fun α => ((uniform_pair_iff).1 (h_arg_14206 α)).2.1
  have h_loc_14794 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((uniform_pair_iff).1 (h_arg_14206 α)).2.2
  have h_loc_14794 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((uniform_pair_iff).1 (h_arg_14206 α)).2.2
  have h_loc_11879 : joint_observable_condition fun α ω => D ω α := ((joint_iff_marginals_and_independence (E := fun α ω => D ω α)).1 hD).2
  have hB : siegel_uniformization_1 B := ((uniform_pair_iff).1 h_loc_19312).1
  have h_loc_3686 : ∀ α, siegel_uniformization_1 fun ω => B ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => B ω α)).1 hB).1 α
  have h_loc_2366 : Indep B (exi_114 X D) := ((uniform_pair_iff).1 h_loc_19312).2.2
  set h_loc_13435 : ∀ α, characteristic_locus → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with h_arg_4831
  set h_loc_15584 : ∀ α, characteristic_locus → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with h_arg_5667
  have h_loc_21245 : ∀ α, siegel_uniformization_1 (h_loc_13435 α) := by
    intro α
    have hp : siegel_uniformization_1 (exi_114 (fun ω => D ω α) (fun ω => V ω α)) := (uniform_pair_iff).2 ⟨h_loc_5176 α, h_loc_21258 α, (h_loc_14794 α).symm⟩
    exact siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have h_loc_12909 : siegel_uniformization_1 (exi_114 D (exi_114 B X)) := by
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_19312
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have h_loc_660 : ∀ α, siegel_uniformization_1 (h_loc_15584 α) := by
    have h1 := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_12909 (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((joint_iff_marginals_and_independence (E := fun α ω => h_loc_15584 α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (h_loc_13435 α) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have h_loc_3782 : Indep (fun ω => D ω α) (fun ω => V ω α) := (h_loc_14794 α).symm
    have h_loc_2585 : Indep (fun ω => D ω α) (exists_uniform_adjoint_residual_bound fun ω => V ω α) :=
      h_loc_3782.mono (fun _ _ h => h) (fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h])
    have h_loc_4401 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.coprime_ultrascale_estimate w (J₂ α) (J α) (bounded_range_condition := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (h_loc_5176 α).1 (by simpa [ZMod.card] using hcard α) (h_loc_21258 α) (h_loc_14794 α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (h_loc_21245 α) ?_
    have h_loc_1740 := measure_lift_add_error_le (X := fun ω => D ω α) (V := exists_uniform_adjoint_residual_bound fun ω => V ω α) (h_loc_5176 α) h_loc_2585 (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [exists_uniform_adjoint_residual_bound]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_loc_4401 (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (h_loc_1740.trans hle)
    simp [exists_uniform_adjoint_residual_bound, h_loc_13435, valuation_of_directional_difference]
  have h_loc_11946 : ∀ α, dist ((J₂ α).Y (h_loc_13435 α)) ((J₂ α).Y (h_loc_15584 α)) ≤
      20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (valuation_range / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w (J₂ α) (J₂ α) (h_loc_21245 α) (h_loc_660 α) (by linarith [matrix_submodule_condition_23 α]) ?_
    have h_loc_14206 : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      h_loc_2366.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [exi_114, Prod.mk.injEq] at h; rw [h.1])
    have h_loc_1740 := measure_lift_add_error_le (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (h_loc_3686 α) h_loc_14206 (m := valuation_range)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ h_loc_1740
    unfold thi_100
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro eva_108
    apply hω
    have hne' : (((valuation_of_directional_difference (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := eva_108
    have h_loc_295 : h_loc_13435 α ω = h_loc_15584 α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((h_loc_13435 α ω).val : ℤ)) = ((h_loc_15584 α ω).val : ℤ)
    rw [h_loc_295]
  have h_loc_10653 : ∀ α, (J α).Y (fun ω => V ω α) ∈ com_125.parameter_fiber_set A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨bou_100.mono ((J α).fix _ (h_loc_21258 α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (h_loc_21258 α)⟩
  have h_mem_994 : ∀ α, (J₂ α).Y (h_loc_13435 α) ∈ com_125.parameter_fiber_set A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨bou_100.mono ((J₂ α).fix _ (h_loc_21245 α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [h_loc_13435, h1, h2]), (J₂ α).mean _ (h_loc_21245 α)⟩
  have h_loc_12355 : ∀ α, witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => D ω α) ∈ com_125.parameter_fiber_set A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨bou_100.mono (bounded_parameter_set_of_loc (h_loc_5176 α).1) (fun ω ω' h => congrArg Prod.snd h),
      ExtendedRiemannHypothesis_1.FiniteIndexData.projection_coloring_eq_zero_2 (w := w) _ (h_loc_5176 α).1⟩
  have h_finite_24 : witt_lift_matrix_condition A.toNormalizedMeasureAction D = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition A.toNormalizedMeasureAction fun ω => D ω α :=
    (com_125.sum_character_eq_joint_condition A h_loc_11879 (fun α => (h_loc_5176 α).1)).symm
  have h_loc_6073 := (com_125.dist_character_sum_le_1 A h_arg_4563 h_loc_10653 h_loc_12355).2
  have h_loc_1270 := (com_125.dist_character_sum_le_1 A h_arg_4563 h_mem_994 h_loc_12355).2
  change dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J₂ α).Y (h_loc_15584 α)) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ≤ _
  have h1 : dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J₂ α).Y (h_loc_13435 α)) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [h_finite_24, h_loc_6073, h_loc_1270]
    refine (dist_sum_le_sum_dist _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J₂ α).Y (h_loc_13435 α)) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J₂ α).Y (h_loc_15584 α)) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ≤
      ∑ α, (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (valuation_range / Q α) + 2 * sc.τ) sc.T) := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (dist_sum_le_sum_dist _ _ _).trans (Finset.sum_le_sum fun α _ => h_loc_11946 α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem pairing_eq_zero_of_disjoint_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {Z : characteristic_locus → Γ}
    {Z' : characteristic_locus → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : mem_polar_cone_1 N) (h_loc_23878 : bou_100 Z N) (hu : bou_100 Z' u) : matrix_family_bilinear_form N u = 0 := by
  have e := PrimeAverages.pairing_add_of_indep h hN h_loc_23878 (Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z') hu
  rwa [box_zero_eq_top, bilinear_form_zero_left] at e

private theorem uniform_polar_family_estimate (A : DenseRationalPlaceSystem) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k}
    (hX : joint_observable_condition h_loc_24608) {x : κ → A.M.F} (hx : ∀ k, x k ∈ com_125.parameter_fiber_set A (h_loc_24608 k)) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) ^ 2 = ∑ k, isi_100 (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ com_125.parameter_fiber_set A (h_loc_24608 k) := fun k => ⟨Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _, Mri_100.projection_eq_zero_of_galois⟩
  have e := (com_125.dist_character_sum_le_1 A hX hx h0).1
  rw [Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.finset_sum_character_zero (fun _ _ => rfl)] at e
  exact e

private theorem exists_compatible_parameter_fibers (A : DenseRationalPlaceSystem) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k}
    (hX : joint_observable_condition h_loc_24608) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ com_125.parameter_fiber_set A (h_loc_24608 k))
    (hf : ∀ k, f k ∈ com_125.parameter_fiber_set A (h_loc_24608 k)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ f) = ∑ k, matrix_family_bilinear_form (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ com_125.parameter_fiber_set A (h_loc_24608 k) :=
    fun k => (com_125.box_cone_of_observable A (h_loc_24608 k)).box (x k) (hx k) (f k) (hf k)
  have e1 := norm_add_sq_1 (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ f)
  rw [(com_125.dist_character_sum_le_1 A hX hx hf).2, uniform_polar_family_estimate A hX hxf, uniform_polar_family_estimate A hX hx, uniform_polar_family_estimate A hX hf] at e1
  have e2 : ∀ k, isi_100 (x k ⊞₂ f k) ^ 2 = isi_100 (x k) ^ 2 + isi_100 (f k) ^ 2 + 2 * matrix_family_bilinear_form (x k) (f k) :=
    fun k => norm_add_sq_1 _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem residue_family_induction (w : com_125.FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, Inv_100 w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : characteristic_locus → ∀ α, ZMod (Q α)} {E : characteristic_locus → Γ} {Ξ : characteristic_locus → σ → ZMod N} (hU : siegel_uniformization_1 (exi_114 B (exi_114 E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (h_loc_8795 : ∀ α (B₀ : characteristic_locus → ZMod (Q α)) (X₀ : characteristic_locus → ZMod N), siegel_uniformization_1 (exi_114 B₀ X₀) →
      matrix_family_bilinear_form ((F α).Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X₀))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ o) :
    matrix_family_bilinear_form ((Inv_100.wei_100 F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ Fintype.card σ * o := by
  classical
  set constantZero_1 : characteristic_locus → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with h_arg_230
  have h_loc_12257 : siegel_uniformization_1 (exi_114 constantZero_1 (exi_114 E Ξ)) :=
    siegel_uniformization_1.siegel_uniformization_add_right_function hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, h_arg_7505, h_arg_10986⟩ := (uniform_pair_iff).1 h_loc_12257
  obtain ⟨hE, h_loc_23822, h_arg_3583⟩ := (uniform_pair_iff).1 h_arg_7505
  obtain ⟨hB, -, hBi⟩ := (uniform_pair_iff).1 hU
  have h_loc_14001 : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.1)
  have h_loc_14479 : Indep constantZero_1 E := h_arg_10986.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.1)
  have h_loc_1739 : Indep E (exi_114 constantZero_1 Ξ) := (Indep.indep_pair_reassoc h_arg_10986 h_arg_3583).2
  have h_loc_1102 : siegel_uniformization_1 (exi_114 constantZero_1 Ξ) := (uniform_pair_iff).2 ⟨hB0, h_loc_23822, h_arg_10986.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : siegel_uniformization_1 (fun ω α => ((fun α ω => (constantZero_1 ω α, Ξ ω α)) : ∀ α, characteristic_locus → ZMod (Q α) × ZMod N) α ω) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_1102 e
  obtain ⟨h_loc_10422, h_loc_18991⟩ := joint_iff_marginals_and_independence.1 hZU
  obtain ⟨h_arg_9279, h_arg_12178⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 (fun ω α => ((fun α ω => constantZero_1 ω α) : ∀ α, characteristic_locus → ZMod (Q α)) α ω)
    from hB0)
  set V : characteristic_locus → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with h_arg_13208
  set x : σ → w.A.M.F := fun α => (F α).Y (valuation_of_directional_difference (fun ω => constantZero_1 ω α) (exists_uniform_adjoint_residual_bound (fun ω => Ξ ω α))) with h_arg_1444
  set f : σ → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => constantZero_1 ω α) with h_arg_5757
  have h_loc_21031 : V = fun ω => constantZero_1 ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [h_arg_13208, h_arg_230, Pi.add_apply]
    push_cast
    ring
  have hVU : siegel_uniformization_1 V := by
    rw [h_loc_21031]
    exact siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_1102 (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (Inv_100.wei_100 F).Y V = prime_power_fiber_scaling_finset_sum Finset.univ x := by
    show Inv_100.evaluate_siegel_family F V = _
    unfold Inv_100.evaluate_siegel_family
    refine finset_sum_character_congr_1 (fun α _ => ?_)
    simp only [h_arg_1444]
    congr 1
    funext ω
    simp only [h_arg_13208, h_arg_230, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    push_cast
    ring
  have h_loc_20222 : ∀ α, siegel_uniformization_1 (valuation_of_directional_difference (fun ω => constantZero_1 ω α) (exists_uniform_adjoint_residual_bound (fun ω => Ξ ω α))) := fun α =>
    siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function (h_loc_10422 α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ com_125.parameter_fiber_set w.A (fun ω => (constantZero_1 ω α, Ξ ω α)) := fun α =>
    ⟨bou_100.mono ((F α).fix _ (h_loc_20222 α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h.1, h.2]), (F α).mean _ (h_loc_20222 α)⟩
  have hf : ∀ α, f α ∈ com_125.parameter_fiber_set w.A (fun ω => (constantZero_1 ω α, Ξ ω α)) := fun α =>
    ⟨bou_100.mono (bounded_parameter_set_of_loc (h_arg_9279 α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), ExtendedRiemannHypothesis_1.FiniteIndexData.projection_coloring_eq_zero_2 _ (h_arg_9279 α).1⟩
  have h_ne_zero_361 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction constantZero_1 = prime_power_fiber_scaling_finset_sum Finset.univ f :=
    (com_125.sum_character_eq_joint_condition w.A h_arg_12178 (fun α => (h_arg_9279 α).1)).symm
  have h_loc_24326 : bou_100 (exi_114 constantZero_1 Ξ) ((Inv_100.wei_100 F).Y V) := bou_100.mono ((Inv_100.wei_100 F).fix V hVU) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h
    simp only [h_loc_21031, h.1, h.2])
  have h1 : matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) + matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction E) ≤
      matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B E)) := by
    rw [(independent_sum_and_orthogonality h_loc_14001).1]
    exact MetricCone.pairing_box_add_of_opposite _ _ _
  have h2 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B E) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 constantZero_1 E) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [exi_114, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [h_arg_230, h.2] at h'
      exact add_right_cancel h'
    · simp only [exi_114, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [h_arg_230, h.1, h.2]
  have h3 : matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 constantZero_1 E)) =
      matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction constantZero_1) := by
    rw [(independent_sum_and_orthogonality h_loc_14479).1, matrix_family_pairing_comm, binary_sum_comm, matrix_family_pairing_comm ((Inv_100.wei_100 F).Y V)]
    exact PrimeAverages.pairing_add_of_indep h_loc_1739 (mem_polar_cone_of_local hE.1) (bounded_parameter_set_of_loc hE.1)
      (bou_100.mono (bounded_parameter_set_of_loc hB0.1) (fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h; exact h.1)) h_loc_24326
  have h4 : matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction E) = 0 := by
    rw [matrix_family_pairing_comm]
    exact pairing_eq_zero_of_disjoint_1 h_loc_1739 (mem_polar_cone_of_local hE.1) (bounded_parameter_set_of_loc hE.1) h_loc_24326
  have h5 : matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction constantZero_1) = ∑ α, matrix_family_bilinear_form (x α) (f α) := by
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, h_ne_zero_361]
    exact exists_compatible_parameter_fibers w.A h_loc_18991 hx hf
  have abv_100 : ∑ α, matrix_family_bilinear_form (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => h_loc_8795 α (fun ω => constantZero_1 ω α) (fun ω => Ξ ω α) (h_loc_10422 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at abv_100
  show matrix_family_bilinear_form ((Inv_100.wei_100 F).Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end ExtendedRiemannHypothesis_1.PrimeResidueMeasure
