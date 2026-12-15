import P.SingletonHeightBoundIff_M69236
noncomputable section
namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 DegreeBounds

theorem nat_indexed_polynomial_property : intermediate_field_polynomial_condition_43 := by
  intro L dl tendsto_coeff_sum_smul pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, first_factor_relation_of_product, hn⟩ := hc.1
    obtain ⟨e, cartan_sum_bracket_generators, he⟩ := hφ.1
    have packing_degree_bound_1 : SublatticeShiftAndTailConditions fun π => e π + (n π + 1) ^ 2 := cartan_sum_bracket_generators.add ((first_factor_relation_of_product.add (.const 1)).pow (.const 2))
    refine matrix_abs_value.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).bounded_aeval_of_common_denominator (e π + (n π + 1) ^ 2) y ∧ (Q π x).finrank_le_sum_local_contributions 1 ((C π x).bounded_aeval_of_common_denominator (e π + (n π + 1) ^ 2) y))
      (dl.exists_hom_witness fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).finrank_le_sum_local_contributions 1
          ((C (ρ.par π) (ρ.pt x)).bounded_aeval_of_common_denominator (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (matrix_abs_value.pull hQ ((ρ.induced_differential_operator (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order)).exists_exponential_counting_parameters fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, first_factor_relation_of_product, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
    have packing_degree_bound_1 : SublatticeShiftAndTailConditions fun π => derivation_eq_on_transcendence_basis (g π) (n π) :=
      (tg.add (.const 1)).add ((first_factor_relation_of_product.add (.const 1)).pow (.const 2))
    have h := exists_frame_matrix_solution (W := W) fd rep hn hg
    refine matrix_abs_value.congr (dl.exists_polynomial_witness_1 (Y := local_section_family Γ C W) (W := local_section_family_1 Γ W) (r := thi_100 Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine matrix_abs_value.congr (Γ := Γ.exists_exponential_counting_parameters (local_section_family_1 Γ W)) (R := fun π x => ∀ w : W π, ∃ P : Place_1 ℂ (C π x.1).K, ∀ Q,
          Q.finrank_le_sum_local_contributions 1 ((C π x.1).bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.hom_bound hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact compatible_section_of_transcendental L dl tendsto_coeff_sum_smul fd rep rel kl ((hc.pull (Hom.family_projection Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.family_projection Γ _)).pull ρ) (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order)
            (parameterized_family_precomp_1 ((dl.var (local_section_family_1 Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.extension_to_section Γ _ _ _ h) _ (frame_witness_bound dl tendsto_coeff_sum_smul rel kl hc packing_degree_bound_1 h)

end w_arith.EffectiveForm_1
