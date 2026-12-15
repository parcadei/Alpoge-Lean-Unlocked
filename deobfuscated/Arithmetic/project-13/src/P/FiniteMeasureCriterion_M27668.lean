import P.ResidueMeasureCondition_M94441

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.FinitePrimeMeasures w_arith.E

theorem finite_measure_criterion_1 : residue_measure_concentration_1 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := Ari_102.number_field_zeta_condition.FinitePrimeMeasures.modular_reduction_distribution (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem modular_measure_criterion : residue_bound_condition := by
  intro σ _ _ q _ Z I K π int_109 hR
  obtain ⟨E₀, J, hd, h_loc_16118, blo_104⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation (σ → ZMod q) (I ∪ K)
  have h_loc_2236 : DependsOn E₀ ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.depends_on_of_finite_support blo_104).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset prime_measure_index) : Set prime_measure_index) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (int_109 α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, int_109 α⟩
  have mul_mem_both : Loc fun ω α => Z α ω % (q : ℤ) := (Ari_102.PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_loc_16118.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := Ari_102.PrimeLocalAnalysis.exists_residue_coupling_1 h_loc_2236 hZc
    (ε := valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q)) fun A => by
      rw [← map_integer_coordinates_eq_pi_1 h_loc_16118, measure_pair_bound_comm]
      have h := (abs_sub_le_iff.1 (abs_measure_sub_le_bound (IntegralFieldRealization.map fun ω α => ((E₀ ω α).val : ℤ))
        (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_of_loc lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_of_loc mul_mem_both) MeasurableSet.of_discrete] at h
      simpa [thi_100] using h
  have wed_100 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.depends_on_reindexed_set hg h_loc_2236
  refine ⟨fun α ω => prime_power_lift_condition_reindex g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (wed_100 fun i hi => e i (by simpa using hi)) α,
    h_loc_16118.prime_power_lift_condition_reindex g, (event_functional_mono fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end w_arith.E.RelationTerm
