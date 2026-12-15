module
public import P.MeasurableSetTwiceLeMul_M78686
public import P.FinitePolynomialSystemEstimate_M25480
public import P.PrimePowerLiftConditionReindex_M74183
public import P.PrimeIdealExtensionStep_M92068
public import P.PrimeIdealExtensionStep_M75466

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.MeasuredLinearIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

theorem projective_vector_compatible (v : OnePoint (ZMod p)) : lattice_atlas_compatible p 2 (projective_line_vector_1 v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem indicator_transform_linear_change {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂)) :
    ∃ B : NormalizedActionData p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, measurable_bounded_on_fundamental_interval p γ → (∀ c : ZMod p, ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ c = D.indicator_transform_at_six γ fun ω => e₁ ω + c * e₂ ω) ∧
        ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B γ OnePoint.infty = D.indicator_transform_at_six γ e₂ := by
  set E : Fin 2 → characteristic_locus → ZMod p := ![e₁, e₂] with h_loc_18443
  have hE : siegel_uniformization_1 fun ω α => E α ω := by
    have h := he.comp (uniform_fibers_of_equiv (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [h_loc_18443, finTwoArrowEquiv]
  obtain ⟨polar_bilinear_form, h_loc_5694⟩ := siegel_uniformization_1.exists_filtered_generators hE
  obtain ⟨B, weight_le, hF, -, -⟩ := D.lattice_atlas_interval_bound hE h_loc_5694
  refine ⟨B, by rw [weight_le]; exact D.fundamental_measure_spec.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials, hF γ _ hγ (basis_add_smul_ne_zero _) (projective_vector_compatible _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, projective_line_vector_1, e, h_loc_18443, Finsupp.single_apply]
  · rw [ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials, hF γ _ hγ (basis_add_smul_ne_zero _) (projective_vector_compatible _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, projective_line_vector_1, e, h_loc_18443, Finsupp.single_apply]

theorem supported_prime_profile_bound {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_1289 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂))
    (s : ℤ) :
    dist (int_109 p (polynomial_point_condition.prime_ideal_extension_step k) (fun v => D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.indicator_transform_at_six (f - error_bound_transform k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := indicator_transform_linear_change D he
  have hc : Function.Injective fun i : Fin k => ((polynomial_point_condition.prime_ideal_extension_step k i : ℤ) : ZMod p) :=
    polynomial_point_condition.fin_three_cast_injective_1 (ZMod p) p hkp
  have hN : (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p (polynomial_point_condition.prime_ideal_extension_step k)).card = k := ScaledFiltrationCompatibility.card_one_point_triple hc
  have h_le_3826 : int_109 p (polynomial_point_condition.prime_ideal_extension_step k) (fun v => D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      real_place_factor p (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p (polynomial_point_condition.prime_ideal_extension_step k)) (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B f) (ScaledFiltrationCompatibility.prime_ideal_extension_step p s) := by
    apply ScaledFiltrationCompatibility.periodic_family_of_injective_residues
    intro i
    show ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B f ((((polynomial_point_condition.prime_ideal_extension_step k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [polynomial_point_condition.prime_ideal_extension_step]
    push_cast
    ring
  rw [h_le_3826, ← (hl _ (measurable_bounded_error_transform k hf)).1, ← (hl _ (measurable_bounded_sub_error_transform k hf)).2]
  have h := dominated_profile_estimate B (ScaledFiltrationCompatibility.filtration_data_of_injective_cast p (polynomial_point_condition.prime_ideal_extension_step k)) (by omega) (s : ZMod p) hm hf hfμ hhi h_mem_1289
  rw [hN] at h
  exact h

end com_125.MeasuredLinearIndependence
