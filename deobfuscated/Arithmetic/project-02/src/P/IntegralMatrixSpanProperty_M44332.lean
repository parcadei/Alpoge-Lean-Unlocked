import P.GradedCoefficientSystem_M40050
import P.LieWordBoundOfInjectiveSumElim_M54676

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

theorem integral_matrix_span_property : integral_matrix_coefficient_bound_1 := by
  intro cartan_sum_bracket_generators sum_mul_map_sub_sum partial_derivative_relations cusp_norm_bounds rel_index_eq_map_mul_ker matrix_family_bilinear_form norm_leading_coeff_mul_le definable_coordinate_bounds L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := partial_derivative_relations L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := rel_index_eq_map_mul_ker L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := cusp_norm_bounds L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := sum_mul_map_sub_sum L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.evaluation_at_injective_places, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → LocalGermData X n x (exists_common_valuation_denominator M x) e ∧ (∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (e j) ≤ 1) ∧
      residue_sequence_condition_1 S n (M.sp x) (monodromy_field_element M) fun j => M.cusp_norm_bounds X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := matrix_family_bilinear_form L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (cartan_sum_bracket_generators Ω F X n).2 d a D _ N e r q ha.lift ha.evaluation_at_injective_places (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := definable_coordinate_bounds L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (norm_leading_coeff_mul_le L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.filtration_data_of_injective_cast, ρ β = 2 * ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S (derivation_component M a) (monodromy_field_element M) β := by
    have : ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S (derivation_component M a) (monodromy_field_element M) (S.adj_100 β) = ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S (derivation_component M a) (monodromy_field_element M) β := by
      have mem : ∀ β ∈ S.filtration_data_of_injective_cast, S.adj_100 β ∈ S.filtration_data_of_injective_cast := fun β hβ => by
        simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.pointwise_refl_eq_1] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.adj_100 S.adj_100 mem mem (fun β _ => S.pointwise_refl_eq_1 β) (fun β _ => S.pointwise_refl_eq_1 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
