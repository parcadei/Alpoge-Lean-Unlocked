module
public import P.ExistsNonnegUniformBound_M14122
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SquareCornerBoundsOfResidueCell_M94480
public import P.DistFinsetSumCharacterLe_M33631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def residue_factorization_condition : Prop :=
  ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, RationalBoxApproximation w sc h η P (fun _ => q) D₁ R₁ o ε → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.InvariantPairApproximation sc Q ((P α).concatenate_intervals h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc q ((P α).concatenate_intervals h η)) (X : ∀ α, characteristic_locus → ZMod q), siegel_uniformization_1 (fun ω α => X α ω) →
      w.WeightedFiberEstimate (w.invariant_approximation_element J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem residue_factorization_holds : residue_factorization_condition := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT h_loc_17165 hQ hD hR J X hX
  choose ζ hζ _ using fun α => prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT h_loc_17165 (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, h_loc_3705, h_le_3344, ⟨h_le_6736⟩⟩ := hQ α
    have hn := prime_power_residue_family_condition.square_corner_bounds_of_residue_cell h_loc_3705 h_le_3344 h_le_6736 (st.ζ α) (ζ α) (X α) ((joint_iff_marginals_and_independence.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : Inv_100 w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((Inv_100.wei_100 fun α => (st.ζ α).toInv_100).Y fun o α => X α o) (w.invariant_approximation_element J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (st.ζ α).Y (X α)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (ExtendedRiemannHypothesis_1.PrimeLogarithm.dist_finset_sum_character_le Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.invariant_approximation_element J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.mab_100 _ hX) hpi)
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono _ (FlatUltrafilterModel.WeightedFiberEstimate.indexed_presentation_of_dist_le _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
