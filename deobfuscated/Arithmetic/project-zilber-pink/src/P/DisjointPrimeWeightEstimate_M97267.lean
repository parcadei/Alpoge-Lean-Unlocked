module
public import P.PrimeFamilyEstimate_M49943
public import P.NeZeroSumElim_M25000
public import P.DistMidpointLe_M96460
public import P.BoundedProfileInterpolation_M37267
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.MapFinsetSum_M10057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.disjoint_prime_weight_estimate (w : FlatUltrafilterModel) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, nonnegative_function_family_bound n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (h_loc_1054 : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset prime_measure_index} (hd : Disjoint I I') {Γ Γ' : Type} {Z : characteristic_locus → Γ} {X' : characteristic_locus → Γ'} (h_loc_18142 : Loc Z)
    (h_loc_4242 : Loc X') (int_109 : observable_relation Z (fin_110 I)) (hZ' : observable_relation (fin_110 I) Z) (hX : observable_relation X' (fin_110 I')) (hX' : observable_relation (fin_110 I') X')
    {Θ scale_eq_1 : Type} [Fintype Θ] [Fintype scale_eq_1] {F F' : characteristic_locus → σ → ZMod ((P : ℕ) ^ n)} {Q : characteristic_locus → Θ} {Q' : characteristic_locus → scale_eq_1}
    (hU : siegel_uniformization_1 (exi_114 (exi_114 F Q) (exi_114 F' Q'))) {η₁ : ℝ}
    (h₁ : dist (witt_lift_matrix_condition (w.core P).W' Z) (witt_lift_matrix_condition (w.core P).W' (exi_114 F Q)) ≤ η₁)
    (h₁' : dist (witt_lift_matrix_condition (w.core P).W' X') (witt_lift_matrix_condition (w.core P).W' (exi_114 F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (h_loc_6163 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, thi_100 (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, thi_100 (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.homogeneous_mem_span_of_degree_gt P n A (fun α o => F o α + F' o α) ⊞₂ θ • witt_lift_matrix_condition (w.A.res P) X') ⊞₂ T • witt_lift_matrix_condition (w.A.res P) Z) ⊞₂
        T • finite_coordinate_element (w.A.res P) I) ⊞₂ θ • finite_coordinate_element (w.A.res P) I')
      (w.homogeneous_mem_span_of_degree_gt P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.homogeneous_mem_span_of_degree_gt P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * int_to_lex_product (2 * τ') (n * Real.log P)) := by
  have h_loc_18499 : siegel_uniformization_1 F := (uniform_pair_iff.1 (uniform_pair_iff.1 hU).1).1
  have h_loc_605 : siegel_uniformization_1 F' := (uniform_pair_iff.1 (uniform_pair_iff.1 hU).2.1).1
  have h_measurable_7 : ∀ α, nonnegative_function_family_bound n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, nonnegative_function_family_bound n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (h_loc_1054 α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := bounded_profile_interpolation (w.sys P hP) h_measurable_7 (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (h_loc_1054 α i μ)) h_loc_18499 h_loc_18142 h_loc_6163 hτ₁ hf
  have h₂' := bounded_profile_interpolation (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (h_loc_1054 α i μ)) h_loc_605 h_loc_4242 h_loc_6163 hτ₁ hf'
  have key := disjoint_coordinate_comparison (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd int_109 hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [FlatUltrafilterModel.homogeneous_span_eq_core_relation w P hP, FlatUltrafilterModel.homogeneous_span_eq_core_relation w P hP, FlatUltrafilterModel.homogeneous_span_eq_core_relation w P hP,
    ← (w.core P).map_valuation_matrix_of_loc h_loc_4242, ← (w.core P).map_valuation_matrix_of_loc h_loc_18142, ← map_finite_coordinate_element (w.core P) I, ← map_finite_coordinate_element (w.core P) I',
    ← (w.core P).map_nnreal_smul, ← (w.core P).map_nnreal_smul, ← (w.core P).map_nnreal_smul, ← (w.core P).map_nnreal_smul,
    ← (w.core P).map_pair_add, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add,
    ← (w.core P).map_pair_add, (w.core P).coordinate_map_isometry.dist_eq]
  exact key

end com_125
