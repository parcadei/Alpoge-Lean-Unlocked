module

public import P.PrimeParameterGrowthBound_M34466
public import P.TranslateCoordinatesBijective_M57399
public import P.SwapBoxFamily_M00198
public import P.SqrtSumSqConst_M56669
public import P.WeightedProductCoordinatewise_M37508

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueConfigurations

variable {w : com_125.FlatUltrafilterModel}

theorem exists_residue_comparison_witness {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → RootEnumerationCertificate}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (subgroup_image_eq_orbit : RootBoxApproximation w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : RationalBoxApproximation w sc h η (Sum.elim P (scale_root_certificates_1 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = ResidueWeights_3.swap_box_family (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) subgroup_image_eq_orbit.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => subgroup_image_eq_orbit.st.ζ (.inr i)
              | .inr i => subgroup_image_eq_orbit.st.ζ (.inl i)
            good := fun
              | .inl i => subgroup_image_eq_orbit.st.good (.inr i)
              | .inr i => subgroup_image_eq_orbit.st.good (.inl i)
            y := ResidueWeights_3.swap_box_family (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) subgroup_image_eq_orbit.st.y
            rat := cartier_image_reindex (FiniteIndexData.uniform_fibers_of_equiv _) subgroup_image_eq_orbit.st.rat
            mab_100 := ?_ }, rfl⟩
  intro X hX
  have hX' := uniformization_comp_1
    (FiniteIndexData.uniform_fibers_of_equiv (ResidueWeights_3.box_sum_comm (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := subgroup_image_eq_orbit.st.mab_100 _ hX'
  have key := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteSubsets.weighted_product_coordinatewise (Equiv.sumComm σ σ) (fun α => (subgroup_image_eq_orbit.st.ζ α).toInv_100) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show Inv_100.evaluate_siegel_family _ X = Inv_100.evaluate_siegel_family _ _
  unfold Inv_100.evaluate_siegel_family
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem exists_finite_residue_comparison {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → RootEnumerationCertificate}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (subgroup_image_eq_orbit : RootBoxApproximation w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : RationalBoxApproximation w sc h η (Sum.elim P (scale_root_certificates_1 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      dist_le_of_observable_family_close s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.InvariantPairApproximation sc (Q k) (root_window_weight h η P k.1),
          Le field_extension_and_tuple_algebraicity.combine_residue_blocks (Inv_100.wei_100 fun k => (J k).toEquivariantApproximation.toInv_100) (invariant_siegel_power N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, ResidueCellEstimate w sc (2 ^ e₃) (root_window_weight h η P k.1), (∀ k, prime_power_residue_family_condition.ResidueMomentBounds (ζ k)) →
        Le (translate_residue_coordinates (field_extension_and_tuple_algebraicity.shadow_coordinates (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (invariant_siegel_power N s.y) (Inv_100.wei_100 fun k => (ζ k).toInv_100) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := ResidueWeights_3.finite_residue_comparison_bound subgroup_image_eq_orbit N
  obtain ⟨s, hs⟩ := exists_residue_comparison_witness subgroup_image_eq_orbit
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact analytic_matrix_bounds_map_1 (FiniteIndexData.uniform_fibers_of_equiv _) subgroup_image_eq_orbit.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteResidueFamilies
