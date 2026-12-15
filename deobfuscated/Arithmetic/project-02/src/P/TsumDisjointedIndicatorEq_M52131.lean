import P.RealJacobianDetEqComplexNormSq_M09940
import P.UniformBoundOnCompactFlats_M84215

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace MeasureChange

private theorem tsum_disjointed_indicator_eq {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end MeasureChange

open MeasureChange in
theorem continuous_measure_analytic_condition : analytic_extension_condition_58 := by
  intro sh map_tensor_action_1 _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, h_loc_4955, h_le_2560, hN⟩ := uniform_bound_on_compact_flats sh map_tensor_action_1 hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (h_loc_4955 k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := domain_subset_of_unit_multiplier h
  have h_loc_752 : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have blo_104 : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn blo_104.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have local_sq_error_cutoff_estimate : ∀ k, V.paired_integrals_eq_diagonal ((disjointed N k).indicator g) =
      U.paired_integrals_eq_diagonal ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := chart_section_integral_formula h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (paired_integrals_congr fun x hx => ?_).trans (key.trans (paired_integrals_congr fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.paired_integrals_eq_diagonal g = V.paired_integrals_eq_diagonal fun x => ∑' k, (disjointed N k).indicator g x :=
        paired_integrals_congr fun x hx => (tsum_disjointed_indicator_eq g (h_le_2560 hx)).symm
    _ = ∑' k, V.paired_integrals_eq_diagonal ((disjointed N k).indicator g) :=
        integral_tsum_1 map_tensor_action_1 h.1 fun k => measurable_restrict_indicator_of_continuous_on (hA k) (hg.mono inter_subset_right)
    _ = U.paired_integrals_eq_diagonal fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr local_sq_error_cutoff_estimate,
          integral_tsum_1 map_tensor_action_1 hU.1 fun k => measurable_restrict_indicator_of_continuous_on (hA k) (hF.mono (h_loc_752 k))]
    _ = _ := integral_eq_of_eq_off_exceptional_set (volume_image_diff_eq_zero sh hU h) fun x hx =>
        tsum_disjointed_indicator_eq _ (h_le_2560 (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
