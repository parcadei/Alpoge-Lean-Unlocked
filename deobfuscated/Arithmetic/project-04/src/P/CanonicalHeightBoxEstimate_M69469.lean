import P.ScaleDominates_M61470
import P.MapPowAndAevalOfMapMulRight_M81997
import P.GenericPointDegreeComparison_M31236
set_option autoImplicit false

namespace UniformPoints_1.FieldArithmetic_1.C
open Set UniformPoints_1.C
theorem canonical_height_box_estimate : UniformPoints_1.C.residue_specialization_principle := by
  intro F K _ _ _ _ fg σ _ _ y D exists_valuation_comparison_family ι κ _ Θ b f m h
  obtain ⟨Z₀, int_109⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := UniformBounds_1.ValuationSubmoduleCriteria.valuation_cover_of_finite_family (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => UniformBounds_1.DifferentialGenerators.valuation_prod_le_filtered_prod O s) (fun u => ∀ A, u.1 ⊆ A → has_scaled_derivative_denominators D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * euler_derivation_extension D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), le_one_sub_inv_mul,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (iterate_two_pow_le_ack i).1) (range_subset_iff.2 fun i => (iterate_two_pow_le_ack i).2)) (image_subset_iff.2 iterate_ack_le_higher_ack))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (int_109.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end UniformPoints_1.FieldArithmetic_1.C
