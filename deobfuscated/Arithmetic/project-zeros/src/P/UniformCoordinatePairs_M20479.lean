module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.CoprimeUltrascaleEstimate_M41127
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.ExistsUniformWeightPowerBound_M38826
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.ExistsRightInverseMinorBound_M22128
public import P.MeasureLiftAddErrorLe_M30674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter

private theorem uniform_coordinate_pairs {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : characteristic_locus → ∀ α, Γ α} {X : characteristic_locus → ∀ α, Δ α} (h : siegel_uniformization_1 (exi_114 A X)) :
    (∀ α, siegel_uniformization_1 fun o => (A o α, X o α)) ∧ joint_observable_condition fun α o => (A o α, X o α) := by
  have hu : siegel_uniformization_1 (fun o (α : σ) => (A o α, X o α)) :=
    siegel_uniformization_1.comp h (f := fun p α => (p.1 α, p.2 α))
      (uniform_fibers_of_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact joint_iff_marginals_and_independence.1 hu

theorem invariant_pair_approximation_refine {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : NormalizedWeightCoordinates κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (a α)) {Q₂ : NormalizedWeightCoordinates κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q₂ α) (a α)) (h_loc_20253 : ∀ α : NormalizedWeightCoordinates κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : NormalizedWeightCoordinates κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {valuation_range t : ℝ}
    (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (ht : ∀ i, valuation_range / Q i ≤ t) (analytic_estimate_of_local_bounds : t ≤ 1 / 4)
    (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → ∀ α : NormalizedWeightCoordinates κ m, ZMod (Q₂ α))
    (hU : siegel_uniformization_1 (exi_114 D (exi_114 B' X))) :
    dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
      ((Inv_100.wei_100 fun α => (J₂ α).toEquivariantApproximation.toInv_100).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((domain_weight_vector 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤
      √(Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (NormalizedWeightCoordinates κ m) * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) with hM
  obtain ⟨hD, hBX, h_loc_20039⟩ := (uniform_pair_iff (E := D) (E' := exi_114 B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (uniform_pair_iff (E := B') (E' := X)).1 hBX
  set V : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => scale_valuation_representation 1 (B' o) (X o) with hV
  have h_loc_10340 : siegel_uniformization_1 V := FiniteIndexData.uniformization_comp_1 padic_coefficient_condition_of_finite _ hBX
  have h_le_6571 : observable_relation V (exi_114 B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show scale_valuation_representation 1 (B' o) (X o) = scale_valuation_representation 1 (B' o') (X o')
    rw [h1, h2]
  have h_loc_10553 : Indep V D := h_loc_20039.symm.mono h_le_6571 (FiniteMeasureModels.random_variable_relation_refl D)
  have h_loc_3782 : siegel_uniformization_1 (exi_114 D V) := uniform_pair_iff.2 ⟨hD, h_loc_10340, h_loc_10553.symm⟩
  obtain ⟨hcu, hci⟩ := uniform_coordinate_pairs h_loc_3782
  have hDs := (joint_iff_marginals_and_independence (E := fun α o => D o α)).1 hD
  have hVs := (joint_iff_marginals_and_independence (E := fun α o => V o α)).1 h_loc_10340
  have h_loc_12549 := (joint_iff_marginals_and_independence (E := fun α o => B' o α)).1 hB'
  have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction D = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => D o α :=
    (sum_character_eq_joint_condition w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : NormalizedWeightCoordinates κ m, characteristic_locus → ZMod (Q₂ α) := fun α => valuation_of_directional_difference (fun o => D o α) (exists_uniform_adjoint_residual_bound fun o => V o α) with hW
  have hDiv : ∀ α : NormalizedWeightCoordinates κ m, Indep (fun o => D o α) (exists_uniform_adjoint_residual_bound fun o => V o α) := fun α =>
    ((uniform_pair_iff (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [exists_uniform_adjoint_residual_bound, h])
  have h_le_4685 : ∀ α, siegel_uniformization_1 (W α) := fun α => Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_of_indep (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : NormalizedWeightCoordinates κ m, characteristic_locus → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((domain_weight_vector 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have h_loc_16156 : ∀ α, siegel_uniformization_1 (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + domain_weight_vector 𝓔 N (X o) α) :=
      h_loc_20039.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_of_indep (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, valuation_of_directional_difference]
    push_cast
    ring
  set x : NormalizedWeightCoordinates κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : NormalizedWeightCoordinates κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : NormalizedWeightCoordinates κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set arithmetic_parameter_bound_3 : NormalizedWeightCoordinates κ m → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => D o α with h_inj_66
  have hgoal : dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (X o)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
      ((Inv_100.wei_100 fun α => (J₂ α).toEquivariantApproximation.toInv_100).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((domain_weight_vector 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) =
      dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) := by
    rw [hF]; rfl
  rw [hgoal]
  set h_loc_24608 : ∀ α : NormalizedWeightCoordinates κ m, characteristic_locus → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with h_loc_3096
  have hmem : ∀ α, x α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧ y α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧
      arithmetic_parameter_bound_3 α ∈ parameter_fiber_set w.A (h_loc_24608 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (h_le_4685 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_le_4685 α)⟩,
      ⟨(bounded_parameter_set_of_loc (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
    · simpa using Inv_100.projection_coloring_eq_zero (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ arithmetic_parameter_bound_3 α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ arithmetic_parameter_bound_3 α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (dist_character_sum_le_1 w.A hci hxf hyf).1
  rw [← (dist_character_sum_le_1 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (dist_character_sum_le_1 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ arithmetic_parameter_bound_3 α) (x α ⊞₂ arithmetic_parameter_bound_3 α) ≤ 50 * sc.e := fun α => by
    have h_loc_14794 : Indep (fun o => V o α) (fun o => D o α) :=
      ((uniform_pair_iff (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have h_loc_5132 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have h_loc_7147 : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.coprime_ultrascale_estimate w (J₂ α) (J α) (bounded_range_condition := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 h_loc_7147 (hVs.1 α) h_loc_14794 (fun d => ((d.val : ℕ) : ℤ)) (h_le_4685 α) ?_
    have h_loc_1740 := measure_lift_add_error_le (X := fun o => D o α) (V := exists_uniform_adjoint_residual_bound fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [exists_uniform_adjoint_residual_bound]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_loc_5132 (by norm_num)]
      linarith [h_loc_20253 α]
    refine le_trans (le_of_eq ?_) (h_loc_1740.trans hle)
    simp [exists_uniform_adjoint_residual_bound, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine com_125.FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w (J₂ α) (J₂ α) (h_le_4685 α) (h_loc_16156 α) analytic_estimate_of_local_bounds ?_
    have h_loc_16392 : Indep (fun o => B' o α) (fun o => domain_weight_vector 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have h_loc_1740 := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_lift_add_error_le (X := fun o => B' o α) (V := fun o => domain_weight_vector 𝓔 N (X o) α) (h_loc_12549.1 α) h_loc_16392
      (b := valuation_range) (fun o => h_loc_7091 (X o) α)
    refine le_trans ?_ (h_loc_1740.trans (ht α.2))
    unfold thi_100
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro eva_108
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + domain_weight_vector 𝓔 N (X o) α := by
      have : V o α = B' o α + ((domain_weight_vector 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, scale_valuation_representation]
      rw [this]; exact eva_108
    have h_loc_295 : W α o = W₂ α o := by
      simp only [hW, hW₂, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
      rw [hV']
      push_cast
      ring
    simp only [exists_uniform_adjoint_residual_bound, h_loc_295]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.ramification_index_pos; positivity
  have exists_normalized_moment_derivative : dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ arithmetic_parameter_bound_3 α) (y α ⊞₂ arithmetic_parameter_bound_3 α) ^ 2 ≤ ∑ _α : NormalizedWeightCoordinates κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have has_deriv_at_linear_mul_difference : dist (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) ≤
      M * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) sc.T) := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : NormalizedWeightCoordinates κ m, (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3)
      ≤ dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) +
        dist (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ arithmetic_parameter_bound_3) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * t + 2 * sc.τ) sc.T) := add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference

end ExtendedRiemannHypothesis_1.PrimeResidueMeasure
