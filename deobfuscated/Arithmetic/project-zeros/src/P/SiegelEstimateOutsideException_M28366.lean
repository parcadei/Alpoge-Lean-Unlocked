module
public import P.SiegelScaleEstimate_M48164
public import P.FinitePolynomialSystemEstimate_M26091
public import P.UniformCriterionIffCongruent_M26108
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeDistribution_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.Full_1

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem siegel_estimate_outside_exception {sc : RationalUltrascale} {τ' e : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : siegel_scale_estimate sc τ' y yp e) :
    sc.ω.hol_101 e fun P => ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      (∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.map_105 P (y.Y X)) ((w.core P).exi_102 (yp P E)) ≤ e := by
  classical
  obtain ⟨first_variable_not_mem_ideal, h_loc_24386, -⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) (Z := fun _ : characteristic_locus => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (h first_variable_not_mem_ideal h_loc_24386) le_rfl fun P _ hP => ?_
  intro X hX E h_loc_22855 hτ
  obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_loc_24386 hX
  have h_loc_1940 : siegel_uniformization_1 (prime_power_lift_condition_reindex g⁻¹ E) := h_loc_22855.prime_power_lift_condition_reindex g⁻¹
  have h_le_4907 : ∀ α, thi_100 (fun o => prime_power_lift_condition_reindex g⁻¹ E o α ≠ derivation_residue_set _ (fun o' => ((first_variable_not_mem_ideal o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (fun o' => ((prime_power_lift_condition_reindex g first_variable_not_mem_ideal o' α).val : ℤ)) o := by
      refine Loc.smooth_curve_pair_function (Loc.exi_114 h_loc_22855.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [derivation_residue_set, ho.1, ho.2]
    have e : (fun o => prime_power_lift_condition_reindex g⁻¹ E o α ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (fun o' => ((first_variable_not_mem_ideal o' α).val : ℤ)) o) =
        prime_power_lift_condition_reindex g⁻¹ (fun o => E o α ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (fun o' => ((prime_power_lift_condition_reindex g first_variable_not_mem_ideal o' α).val : ℤ)) o) := by
      conv_lhs => rw [← FiniteSetMeasure.reindex_inv_reindex_1 g first_variable_not_mem_ideal]
      rfl
    rw [e, frame_matrix_reindex_eq _ hA]
    exact hτ α
  have key := hP (prime_power_lift_condition_reindex g⁻¹ E) h_loc_1940 h_le_4907
  have hy : y.Y (prime_power_lift_condition_reindex g first_variable_not_mem_ideal) = g • y.Y first_variable_not_mem_ideal := (y.eqv g first_variable_not_mem_ideal h_loc_24386).symm
  have hyp : yp P E = g • yp P (prime_power_lift_condition_reindex g⁻¹ E) := by
    rw [hE P g _ h_loc_1940, ← FiniteSetMeasure.reindex_mul, mul_inv_cancel, FiniteSetMeasure.residue_reindex_one]
  rw [hy, hyp, Core.map_smul_residue, map_to_residue_field_smul, _root_.dist_smul]
  exact key

end ExtendedRiemannHypothesis_1.Full_1.PrimeDistribution_1
