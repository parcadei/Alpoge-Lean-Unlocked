import P.Ground_M20203
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem fiber_fst_eq_iff {L : Type} [Field L] (S : FiniteFieldFamily L) {β : S.monodromy_comparison_condition} (hβ : β ∈ S.filtration_data_of_injective_cast) (h : S.val (S.adj_100 β).1 = 2) :
    S.nonproportional_of_distinct_unit_residues β ∈ S.filtration_data_of_injective_cast ∧ S.nonproportional_of_distinct_unit_residues β ≠ β ∧ ∀ γ ∈ S.filtration_data_of_injective_cast, γ.1 = (S.adj_100 β).1 ↔ γ = S.adj_100 β ∨ γ = S.adj_100 (S.nonproportional_of_distinct_unit_residues β) := by
  have ex : ∃ β' ∈ S.filtration_data_of_injective_cast, β' ≠ β ∧ (S.adj_100 β').1 = (S.adj_100 β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.adj_100 β).1 by omega) (S.adj_100 β)
    exact ⟨S.adj_100 γ, S.adjoint_mem_iff.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.pointwise_refl_eq_1]),
      by rw [S.pointwise_refl_eq_1]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := ex.choose_spec
  rw [show ex.choose = S.nonproportional_of_distinct_unit_residues β from (dif_pos ex).symm] at f1 f2 map_ring_bifiltration_exp_mul_exp
  have e : ({S.adj_100 β, S.adj_100 (S.nonproportional_of_distinct_unit_residues β)} : Finset S.monodromy_comparison_condition) = S.filtration_data_of_injective_cast.filter fun γ => γ.1 = (S.adj_100 β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr f1, map_ring_bifiltration_exp_mul_exp⟩
    · rw [Finset.card_pair fun e => f2 (S.adjoint_relation_injective_1 e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem finite_submodule_norm_estimate : finite_submodule_generation_condition := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, le_one_sub_inv_mul, fun S' I => ?_⟩
  · obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := fiber_fst_eq_iff S hβ h
    have tt := (map_ring_bifiltration_exp_mul_exp _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.adjoint_relation_injective_1 ((((fiber_fst_eq_iff S f1 (tt ▸ h)).2.2 _ (S.adjoint_mem_iff.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.adjoint_relation_injective_1 e).symm)).symm, map_ring_bifiltration_exp_mul_exp⟩
  · have power_growth_estimate_of_le_pow := S.adjoint_mem_iff.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [FiniteFieldFamily.level_seven_fiber_relations, Finset.mem_filter, hβ, power_growth_estimate_of_le_pow, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.adj_100 β).1 = 0 := by
      have := (hS.1 (S.adj_100 β).1).1
      omega
    have v2 : S.val (S.adj_100 β).1 = 2 := by
      have := a1 (S.adj_100 β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, map_ring_bifiltration_exp_mul_exp⟩ := fiber_fst_eq_iff S hβ v2
    have polynomial_bound_by_sixth_power := S.adjoint_mem_iff.mpr f1
    exact ⟨v2, f1, S.pointwise_refl_eq_1 (S.nonproportional_of_distinct_unit_residues β) ▸ (hS.2 _ polynomial_bound_by_sixth_power).mp ((map_ring_bifiltration_exp_mul_exp _ polynomial_bound_by_sixth_power).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.exists_integral_commutator_expansion :=
    have tb := fun i => Place_1.place_map_bijective ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => Place_1 L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => Place_1 L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.exists_integral_commutator_expansion β ∈ S'.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast := fun β => by
    rw [S.mem_moved_set_iff_1, S'.mem_moved_set_iff_1, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.function_field_genus_eq _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
