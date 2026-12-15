import P.HeightBoundOfValuationBound_M93851
import P.ExistsIntermediateFieldDescent_M80317

set_option autoImplicit false
namespace finite_scale_index.WeightedAutomorphyFactor
open Set SiegelGeometry.F differential_continuity_condition.ControlledDifferentialFactorization ArithmeticPlaces

theorem finite_integer_bound : finite_group_condition_4 := fun n1 A G _ a Λ X 𝓕 𝓕' is_subalgebra_orbit_image h_arg_2979 c n s1 s2 mul_vec_eq_zero_of_det_ne_zero => by
  have transfer_definable_iff_from_distinguished_model := fun {W} (w : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) => orbit_image_invariance c.cl n1 n c.act c.definable_of_prime_presentations (fun S u γ _ => s1 S u γ) s2 mul_vec_eq_zero_of_det_ne_zero w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      linear_independence_field_intersection a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [linear_independence_field_intersection, biInter_empty, inter_univ]
    | insert _ _ ih => rw [linear_independence_field_intersection, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have is_semisimple_ad_of_commuting := fun {W} (w : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) => subset_lattice_closure c.act (closed_subset_cone w.1)
  refine ⟨fun V W => exi_145 c n1 n transfer_definable_iff_from_distinguished_model, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n transfer_definable_iff_from_distinguished_model (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (is_semisimple_ad_of_commuting w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((is_semisimple_ad_of_commuting y.1).trans (h.2 ⟨c.fg_adjoin_and_is_transcendence_basis y.1, (lattice_span_value_mono y.2).trans ((c.cl Z).1 z).2.subset⟩ (lattice_span_value_mono l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ tendsto_coeff_sum_smul a Z q}, ⟨c.fg_adjoin_and_is_transcendence_basis h.1.1, lattice_span_value_mono (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, rfl⟩ := closed_refinement_of_subset c.cl n1 n c.act c.definable_of_prime_presentations y.1
    (m {V | SiegelGeometry.F.Closed_1 X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := exists_translate_covering_domain n1 n c.definable_of_prime_presentations h.1.1 mixed_anticommutator_eq_scaled_delta.1 ((is_semisimple_ad_of_commuting h.1.1).trans l)
  exact (orbit_span_image_eq c.act t (closed_subset_cone mixed_anticommutator_eq_scaled_delta.1)).superset.trans
    (lattice_span_value_mono (h.2 ⟨matrix_domain_condition_image c.act c.definable_of_prime_presentations t mixed_anticommutator_eq_scaled_delta, adjoin_generator_comparison c z h.1.2 b y2⟩ b))

end finite_scale_index.WeightedAutomorphyFactor
