module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.PairingSingletonEqIntegral_M94734
public import P.ExistsRightInverseMinorBound_M22128
public import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem uniform_pairs_and_independent {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : characteristic_locus → ∀ α, Γ α} {X : characteristic_locus → ∀ α, Δ α} (h : siegel_uniformization_1 (exi_114 A X)) :
    (∀ α, siegel_uniformization_1 fun o => (A o α, X o α)) ∧ joint_observable_condition fun α o => (A o α, X o α) := by
  have hu : siegel_uniformization_1 (fun o (α : σ) => (A o α, X o α)) :=
    FiniteIndexData.uniformization_comp_1 (f := fun p α => (p.1 α, p.2 α))
      (FiniteIndexData.uniform_fibers_of_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact joint_iff_marginals_and_independence.1 hu

theorem residue_modulus_growth_bound {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (h_loc_21966 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ α, w.InvariantPairApproximation sc (Qs α) (as α)) {ζ : ∀ α, ResidueCellEstimate w sc (qs α) (as α)} (hζ : ∀ α, ResidueMomentBounds (ζ α)) :
    SquareCornerBounds (exists_algebraically_closed_lift 1 qs (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
      (neg_mul_error_bound sc 1 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, h_le_5470⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (Qs α)) hX.1
  have h_loc_12507 : siegel_uniformization_1 (exi_114 X A) := uniform_pair_iff.2 ⟨hX, hA, h_le_5470.symm⟩
  have h_loc_22706 : siegel_uniformization_1 (exi_114 A X) := uniform_pair_iff.2 ⟨hA, hX, h_le_5470⟩
  obtain ⟨hcu, hci⟩ := uniform_pairs_and_independent h_loc_22706
  have hXs := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  have hAs := (joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA
  have h_loc_16187 : bou_100 X ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) := (Inv_100.wei_100 fun α => (ζ α).toInv_100).fix X hX
  have h_le_8635 : mem_polar_cone_1 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) := mem_polar_cone_of_action_eq_zero ((Inv_100.wei_100 fun α => (ζ α).toInv_100).mean X hX)
  have h_loc_16477 : filtration_level_condition_bounded_filtration_map X ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) =
      (Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X :=
    ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_filtration_map_add_smul w.A.toNormalizedMeasureAction hX.1 hA.1 h_le_5470.symm h_le_8635 h_loc_16187 1
  show dist ((push (product_siegel_family_1 1 qs (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))).Y X) _ ≤ _
  rw [push_family_apply_1 _ X A h_loc_12507, ← h_loc_16477]
  refine (SiegelGeneratorStep.dist_filtration_map_le_2 X _ _).trans ?_
  show dist (Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => combine_residue_families_1 (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A)
    (Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction A) ≤ _
  have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction A = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A o α :=
    (sum_character_eq_joint_condition w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set h_loc_24608 : ∀ α, characteristic_locus → ZMod (Qs α) × ZMod (qs α) := fun α o => (A o α, X o α) with h_loc_3096
  set x : σ → w.A.M.F := fun α => (J α).Y (valuation_of_directional_difference (fun o => A o α) (exists_uniform_adjoint_residual_bound fun o => X o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A o α with hf
  have hS : ∀ α, (fun o => combine_residue_families_1 (A o) (X o) α) = valuation_of_directional_difference (fun o => A o α) (exists_uniform_adjoint_residual_bound fun o => X o α) := by
    intro α
    funext o
    simp [combine_residue_families_1, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
  have blo_104 : Inv_100.evaluate_siegel_family (fun α => (J α).toEquivariantApproximation.toInv_100) (fun o => combine_residue_families_1 (A o) (X o)) = prime_power_fiber_scaling_finset_sum Finset.univ x := by
    unfold Inv_100.evaluate_siegel_family
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have int_109 : Inv_100.evaluate_siegel_family (fun α => (ζ α).toInv_100) X = prime_power_fiber_scaling_finset_sum Finset.univ x' := rfl
  rw [blo_104, int_109]
  have hmem : ∀ α, x α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧ x' α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧
      f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := by
    intro α
    have h_le_2083 : siegel_uniformization_1 fun o => A o α := hAs.1 α
    have h_loc_2770 : siegel_uniformization_1 fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (exists_uniform_adjoint_residual_bound fun o => X o α) :=
      ((uniform_pair_iff (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [exists_uniform_adjoint_residual_bound, h])
    have h_ne_zero_275 : siegel_uniformization_1 (valuation_of_directional_difference (fun o => A o α) (exists_uniform_adjoint_residual_bound fun o => X o α)) := Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_of_indep h_le_2083 hind
    have h_finite_53 : observable_relation (valuation_of_directional_difference (fun o => A o α) (exists_uniform_adjoint_residual_bound fun o => X o α)) (h_loc_24608 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ h_ne_zero_275).mono h_finite_53, (J α).mean _ h_ne_zero_275⟩,
      ⟨((ζ α).fix _ h_loc_2770).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_loc_2770⟩,
      ⟨(bounded_parameter_set_of_loc h_le_2083.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using Inv_100.projection_coloring_eq_zero (w := w) (1 : ℝ≥0) _ h_le_2083
  have hxf : ∀ α, x α ⊞₂ f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have h_loc_9919 : ∀ α, x' α ⊞₂ f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(dist_character_sum_le_1 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (dist_character_sum_le_1 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (dist_character_sum_le_1 w.A hci hxf h_loc_9919).1
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_8855 : 0 < sc.T := by linarith
  have h_mem_229 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h3 := Real.sq_sqrt h_loc_8855.le
    have h2 : (2 : ℝ) ≤ √sc.T := by nlinarith [Real.sqrt_nonneg sc.T, sc.hundred_le_thirtieth_power]
    nlinarith [Real.sqrt_nonneg sc.T]
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Qs α) (hQ α) ((h_loc_21966 α).trans h_mem_229) (J α) (fun o => A o α) (fun o => X o α) (hcu α)
  have hT : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have has_deriv_at_linear_mul_difference : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ f α) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have exists_normalized_moment_derivative : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α ⊞₂ f α) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x' α ⊞₂ f α) ≤
      1 / sc.T * √(Fintype.card σ) := by
    have h := Real.sqrt_le_sqrt has_deriv_at_linear_mul_difference
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hlo_101 : 1 / sc.T ≤ neg_mul_error_bound sc 1 := by
    unfold neg_mul_error_bound
    have h1 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1
  exact exists_normalized_moment_derivative.trans (mul_le_mul_of_nonneg_right hlo_101 (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
