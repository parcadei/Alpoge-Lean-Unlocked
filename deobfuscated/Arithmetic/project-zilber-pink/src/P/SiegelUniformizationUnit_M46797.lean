module
public import P.BaseChangeCompatibility_M95510
public import P.DistLeOfRareResidueError_M33057
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.PrimeFamilyEstimate_M49943
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.EventuallyAndOfFieldExtensions_M51302
import P.ExistsUniformTraceBound_M17797
import P.PrimePowerLiftConditionReindex_M74183
import P.FinitePolynomialSystemEstimate_M25480
import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.ResidueDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_unit_1 {Γ : Type} [Fintype Γ] {E : characteristic_locus → Γ} (h : siegel_uniformization_1 E) : siegel_uniformization_1 fun o (_ : Unit) => E o := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem residue_condition_unit {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) :
    w.prime_power_residue_condition_1 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨siegel_uniformization_unit_1 h.1, fun _ => h.2⟩

theorem unit_family_eq_cone (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)) : w.homogeneous_mem_span_of_degree_gt P n (fun _ : Unit => a) E = w.con_100 P n a (E ()) := by
  unfold com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt prime_power_fiber_scaling_finset_sum
  simp [Finset.univ_unique, box_zero_eq_top]

theorem unit_cone_eq_1 (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : characteristic_locus → ZMod ((P : ℕ) ^ n)) : w.homogeneous_mem_span_of_degree_gt P n (fun _ : Unit => a) (fun _ => E) = w.con_100 P n a E := by
  simp [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, prime_power_fiber_scaling_finset_sum, box_zero_eq_top]

theorem rare_residue_error_eq_residue_map (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P y = w.map_105 (w.pair_of_node_eq_some P hP) y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error
  rw [dif_pos hP]
  rfl

theorem residue_error_smul (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (g : residue_coordinate_space) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P (g • y) = g • w.dist_le_of_rare_residue_error P y := by
  rw [rare_residue_error_eq_residue_map w hP, rare_residue_error_eq_residue_map w hP]
  exact MaskedCoefficientBounds.residue_map_permute _ _ g y

theorem prime_power_lift_reindex {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (hV : Loc V) (g : residue_coordinate_space)
    (h : w.prime_power_lift_condition_1 P n τ E (prime_power_lift_condition_reindex g V)) : w.prime_power_lift_condition_1 P n τ (prime_power_lift_condition_reindex g⁻¹ E) V := by
  refine ⟨h.1.prime_power_lift_condition_reindex g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.pow_100 P n (prime_power_lift_condition_reindex g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, blo_104⟩ := hV.prime_power_lift_condition_reindex g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : prime_power_lift_condition_reindex g V o = prime_power_lift_condition_reindex g V o' :=
      blo_104 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => prime_power_lift_condition_reindex g⁻¹ E o ≠ w.pow_100 P n (V o)) = prime_power_lift_condition_reindex g⁻¹ (fun o => E o ≠ w.pow_100 P n (prime_power_lift_condition_reindex g V o)) := by
    conv_lhs => rw [← FiniteMeasureModels.reindex_inv_cancel g⁻¹ V, inv_inv]
    rfl
  rw [e, frame_matrix_reindex_eq g⁻¹ hA]
  exact h.2

theorem uniformization_error_bound_2 (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, nonnegative_function_family_bound n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.IndexedClassPresentation ω n a β X x e τ ε) (g : residue_coordinate_space) :
    w.IndexedClassPresentation ω n a β (prime_power_lift_condition_reindex g X) (g • x) e τ ε := by
  have hV : Loc (w.conjugate_integer_family β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [FlatUltrafilterModel.conjugate_integer_family, h']⟩
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have hSp : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 hP)
  have hle_121 : w.prime_power_lift_condition_1 P n τ (prime_power_lift_condition_reindex g⁻¹ E) (w.conjugate_integer_family β X) := prime_power_lift_reindex hV g hE
  have hU : siegel_uniformization_1 fun o (_ : Unit) => prime_power_lift_condition_reindex g⁻¹ E o := siegel_uniformization_unit_1 hle_121.1
  have hm := w.exists_derivation_over_algebraic_extension.residue_reindex_bound_1 P h7 (fun _ : Unit => ha P hP) g hU
  rw [unit_family_eq_cone, unit_family_eq_cone] at hm
  simp only [FiniteMeasureModels.reindex_inv_cancel] at hm
  rw [residue_error_smul w hSp, ← hm]
  calc _ = dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.con_100 P n a (prime_power_lift_condition_reindex g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ hle_121

end com_125.Field.Quantitative_1.ResidueDistribution_8
