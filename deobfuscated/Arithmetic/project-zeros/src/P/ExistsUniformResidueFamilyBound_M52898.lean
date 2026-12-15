module

public import P.WittCoordinateBound_M20223
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ValuationComparisonOfLinearForms_M42529
public import P.ExistsRootCertificateThreshold_M94518
public import P.BijectiveCombineResidues_M09493
public import P.ExistsRefinedAffineRelation_M76418
public import P.ExistsResidueThresholds_M05954
public import P.ExistsUltrascaleConstants_M13078
public import P.TranslateCoordinatesBijective_M57399
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SeparatedScaleBounds_M23067
import P.DistEqCoordinateDist_M25890

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem exists_uniform_residue_family_bound (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ is_admissible_complex_vector : ℝ, 0 < is_admissible_complex_vector → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → NumberFieldApproximationData η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ is_admissible_complex_vector * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : RationalBoxApproximation w sc h η (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5),
    prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).concatenate_intervals h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 5) →
    Nonempty (UniformModulusBoxApproximation w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))) η m 0 (integer_scale η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) := by
  obtain ⟨c₀, h_le_487⟩ := CutOutInWeight_1.invariant_projector_estimate hH
  obtain ⟨h_arg_5780, h_le_8075⟩ := FiniteScaleEstimates.root_enumeration_bound c₀
  obtain ⟨h_arg_7824, h_mem_2078⟩ := FiniteScaleEstimates.exists_root_certificate_threshold hH c₀
  obtain ⟨h_arg_8369, mem_of_coeff_mem⟩ := FiniteResidueFamilies.exists_residue_thresholds hH
  obtain ⟨h_arg_6316, h_loc_4948⟩ := FiniteResidueFamilies.exists_ultrascale_constants c₀
  refine ⟨h_arg_5780 + h_arg_7824 + h_arg_8369 + h_arg_6316, fun is_admissible_complex_vector hKc => ?_⟩
  obtain ⟨C, integral_finset, analytic_extension_condition_14⟩ := h_loc_4948 is_admissible_complex_vector hKc
  refine ⟨C, integral_finset, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := h_le_8075 ce (by omega)
  obtain ⟨c₂, blo_104⟩ := h_mem_2078 ce (by omega)
  obtain ⟨c₃, h_loc_5678⟩ := mem_of_coeff_mem ce (by omega)
  obtain ⟨c₄, hN⟩ := analytic_extension_condition_14 ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn h_loc_22189 nonvanishing_on_closed_ball_of_frequently hm h_loc_17340 hg hK hN1 hN2 hz hq hη
    hD h_loc_9999 hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow s h_loc_20990
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.hundred_le_thirtieth_power; positivity) hS.scale_pow_le_2
  have hlt_103 : 0 < η := h_loc_22189.coeff_gap_sub_one
  have complex_coordinates : η ≤ 1 / 50 := h_loc_22189.error_le_inv_two_pow.trans (by norm_num)
  have hβ : (FinitePartition_3.interval_ball_data hh hlt_103 complex_coordinates 0 (integer_scale η)).β = h := by simp [FinitePartition_3.interval_ball_data]
  have hP : ∀ α, (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).AffineRelationSystem m 0 (integer_scale η) := fun α =>
    FiniteResidueFamilies.exists_refined_affine_relation hlt_103 (hg α) (fun k hk => h_loc_17340 α k hk)
  have residue_specialization_index : FiniteScaleEstimates.UltrascaleStepBounds ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) (fun _ => side) U :=
    ⟨hS, hn, h_loc_22189, inferInstance, by linarith [h_loc_22189.names, h_loc_22189.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, nonvanishing_on_closed_ball_of_frequently, dedekind_valuation⟩
  obtain ⟨h_loc_22471, h_loc_4049, ⟨Ω, h_loc_19247⟩, h_loc_19177⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) (fun _ => side) U hh hlt_103 complex_coordinates residue_specialization_index
  obtain ⟨h_loc_16021, hM1, hM2, hM3, contains_special_linear_2, h_loc_3603, h5, h_arg_12795, h_loc_13265⟩ := blo_104 c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) (fun _ => side) U residue_specialization_index
  obtain ⟨⟨h_arg_4243, h_arg_13348, h_arg_6138, h_arg_3174, h_arg_5192, h_arg_453⟩, ⟨continuity_condition_1, analytic_condition_3, h_arg_14280, h_arg_1667, h_arg_4823, h_arg_1503, h_arg_2726, h_arg_3938⟩, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, triple_mul_le_cube, continuity_condition_9, h_ne_zero_678, h_le_1824,
    h_le_14, h_arg_4181, h_loc_20936, h_ne_zero_1115⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn h_loc_22189 nonvanishing_on_closed_ball_of_frequently hm h_loc_17340 hg
    hK hN1 hN2 hz hq hη hD h_loc_9999 hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow
  obtain ⟨y, hyR, h_mem_1263, hyA⟩ := h_loc_5678 c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (g α)) U residue_specialization_index hD h_arg_453 (by positivity) le_rfl h_arg_4243 h_arg_13348 h_arg_6138 h_arg_3174 h_arg_5192 double_le_scaled_pow s h_loc_20990
  let J : ∀ α : σ₁ ⊕ σ₀, w.InvariantPairApproximation sc (2 ^ side) ((RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).concatenate_intervals h η) := fun α => (h_loc_16021 α).some
  let analytic_polynomial_bound_3 : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have h_loc_21332 : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((FinitePartition_3.interval_ball_data hh hlt_103 complex_coordinates 0 (integer_scale η)).β * sc.T) ^ c₀ ≤ analytic_polynomial_bound_3 α := by
    intro α
    rw [hβ]
    exact hM1 α
  have h_loc_14921 : ∀ α (Q : ℕ) [NeZero Q], analytic_polynomial_bound_3 α ≤ Q → Q ≤ analytic_polynomial_bound_3 α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.InvariantPairApproximation sc Q ((RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).concatenate_intervals h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_loc_17531 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have h_loc_10738 : ∀ i, (q' i : ℝ) * ((FinitePartition_3.interval_ball_data hh hlt_103 complex_coordinates 0 (integer_scale η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact h_arg_12795 (Sum.inr i)
  let ζ' : ∀ i, ResidueCellEstimate w sc (q' i) ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))).concatenate_intervals h η) := fun i =>
    (h_loc_13265 (Sum.inr i)).choose
  have hζ' : ∀ i (X : characteristic_locus → ZMod (q' i)), siegel_uniformization_1 X →
      |isi_100 ((ζ' i).Y X) ^ 2 - profile_comparison sc.n ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))).concatenate_intervals h η)
        ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))).concatenate_intervals h η)| ≤ 1 / sc.T :=
    fun i X hX => (h_loc_13265 (Sum.inr i)).choose_spec.norm_sq_eq_step_sum X hX
  have hy₀ : ∀ X : characteristic_locus → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), siegel_uniformization_1 X →
      w.WeightedFiberEstimate (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤
          (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, h_mem_1263 J X hX⟩
  have hI : masked_coefficient_condition_1 w.A := fun ℓ x x' hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'
  obtain ⟨bounded_range_condition, h_le_7275, y', -, hnr, exists_log_height_bound_of_monic, -, hkp, -⟩ := h_le_487 w hI sc (FinitePartition_3.interval_ball_data hh hlt_103 complex_coordinates 0 (integer_scale η))
    (2 * Θ) (side * Real.log 2) h_loc_4049 σ₁ σ₀ N (fun α => (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).concatenate_intervals h η) (fun _ => 2 ^ side) Ω
    h_loc_19247 J analytic_polynomial_bound_3 h_loc_21332 hM2 h_loc_14921 q' h_loc_17531 h_loc_10738 ζ' hζ' y _ _ _ (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) hy₀ continuity_condition_1 analytic_condition_3 h_arg_14280
    (by rw [hβ]; exact h_arg_1667) h_arg_4823 h_arg_1503 h_arg_2726 h_arg_3938 ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_loc_19177 polynomial_bound_by_sixth_power (by rw [hβ]; exact eight_mul_sq_le_add_three_cube)
    (by rw [hβ]; exact mixed_sum_le_cube)
  have h_loc_14917 : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_loc_14917 h_ne_zero_1115
    linarith
  have h_loc_3494 : prime_power_residue_family_condition.siegel_scale_bounds sc (fun α : σ₁ × Fin N => (RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inl α.1))).concatenate_intervals h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) := by
    intro Q _ hQ hQl J'
    have h_monic_37 : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (contains_special_linear_2 (Sum.inr j)).1
    have h_loc_16388 : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(contains_special_linear_2 (Sum.inr j)).2.1, h_arg_4181⟩
    let J₀ : ∀ j : σ₀, w.InvariantPairApproximation sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr j))).concatenate_intervals h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have h_le_2815 : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := FiniteScaleEstimates.siegel_family_sum_modulus_bound (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (RootEnumerationCertificate.exists_refined_invariant_approximation (g α)).concatenate_intervals h η) y hyA h_monic_37 h_loc_16388 J₀ hQ h_le_2815 J'
    exact family_le_mono (hkp _ _ hk) h_le_14
  let h_loc_21672 : ∀ k : σ₁ × Fin N, ResidueCellEstimate w sc (2 ^ side) ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inl k.1))).concatenate_intervals h η) := fun k =>
    (prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds h_loc_22471 (h_loc_3603 (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have h_mem_989 : ∀ k, (h_loc_21672 k).toInv_100 = (J (Sum.inl k.1)).toEquivariantApproximation.toInv_100 ∧ prime_power_residue_family_condition.ResidueMomentBounds (h_loc_21672 k) := fun k =>
    (prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds h_loc_22471 (h_loc_3603 (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (Inv_100.wei_100 fun k : σ₁ × Fin N => (h_loc_21672 k).toInv_100) =
      Inv_100.wei_100 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toEquivariantApproximation.toInv_100 := by
    congr 1
    funext k
    exact (h_mem_989 k).1
  refine ⟨⟨⟨h_loc_21672, fun k => (h_mem_989 k).2, y', cartier_image_condition_mono exists_log_height_bound_of_monic continuity_condition_9 (by rw [hβ]; exact triple_mul_le_cube) h_ne_zero_678, ?_⟩, h_loc_3494⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans h_le_1824

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights
