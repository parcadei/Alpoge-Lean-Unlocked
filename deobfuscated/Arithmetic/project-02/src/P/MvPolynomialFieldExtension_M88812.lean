import P.MatrixBoundExists_M00388
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial PolynomialCoordinates_2

theorem mv_polynomial_field_extension : polynomial_evaluation_condition_22 := by
  rintro iterated_bound_of_le SL ⟨G, hG, L⟩
  exact {
    pure := matrix_abs_value_const L
    not := matrix_absolute_value_not hG L
    and := matrix_abs_value_and hG L
    or := matrix_condition_or hG L
    imp := matrix_abs_value_imp hG L
    iff := matrix_abs_value_iff hG L
    hom_bound := fun blo_104 h => matrix_abs_value_forall_2 hG L blo_104 (h _ (Hom.reindex_projection _ _) fun p => p.2)
    exists_block_witness := fun blo_104 h => matrix_condition_exists_index hG L blo_104 (h _ (Hom.reindex_projection _ _) fun p => p.2)
    finite_index_bound_eq := fun hn h => matrix_abs_value_bounded_forall hG L hn (h _ (Hom.reindex_projection _ fun π => Fin (_ + 1)) (fun p => p.2.val) (bounded_sigma_fin_index hn))
    exists_fin_indexed_witness := fun hn h => matrix_abs_value_bounded_exists hG L hn (h _ (Hom.reindex_projection _ fun π => Fin (_ + 1)) (fun p => p.2.val) (bounded_sigma_fin_index hn))
    exists_polynomial_witness_1 := matrix_bound_of_extension hG L
    polynomial_criterion_3 := matrix_abs_value_of_witness
    exists_hom_witness := fun h => matrix_abs_value_exists hG L (h _ (Hom.family_projection _ _) (fun _ x => x.2) (parameterized_family_snd L _))
    polynomial_bound_eq_1 := fun h => matrix_abs_value_forall_family hG L (h _ (Hom.family_projection _ _) (fun _ x => x.2) (parameterized_family_snd L _))
    exists_polynomial_witness := fun h => matrix_condition_exists_scalar hG L (h _ (Hom.family_projection _ fun _ => Unit) (fun _ x => x.2 ()) (scalar_family_unit_projection L))
    polynomial_bound_eq_2 := fun h => matrix_abs_value_forall_1 hG L (h _ (Hom.family_projection _ fun _ => Unit) (fun _ x => x.2 ()) (scalar_family_unit_projection L))
    given := section_relation_pullback hG L
    polynomial_bound_eq := section_relation_descent hG L
    var := parameterized_family_snd L
    zero := polynomial_zero_locus_definable hG L
    subst := parameterized_family_transfer hG L SL
    sta_101 := relation_of_same_power_classes iterated_bound_of_le }

end w_arith.EffectiveForm_1
