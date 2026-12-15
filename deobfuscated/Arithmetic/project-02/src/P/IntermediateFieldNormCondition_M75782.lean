import P.Full_M70473
import P.TendstoOfFlatValuationTransfer_M08963

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module
open scoped NNReal

theorem intermediate_field_norm_condition_3 : ultrascale_ball_condition := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε modular_value h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v wed_100 => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (auxiliary_index_card_le.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v wed_100).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (one_le_prod_max_abs_1 _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, is_algebraic_of_mem_adjoin_1, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, component_mul_projection_apply⟩ := hP M P H
  obtain ⟨N', -, q, lie_adjoint_matrix⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', modular_value.mono p, rfl⟩ _ ⟨N', modular_value.mono q, rfl⟩ _ ⟨H, modular_value, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ modular_value, c _ (modular_value.mono p), c _ (modular_value.mono q), (hH F M η e).1 _ _ _ component_mul_projection_apply, (hH F M η e).1 _ _ _ lie_adjoint_matrix]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z modular_value
  refine ⟨a * n, ?_⟩
  have := EffectiveForm_1.add (EffectiveForm_1.local_data_add_nsmul hn a) ha
  rwa [component_mul_projection_apply, lie_adjoint_matrix, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
