module

public import P.ResidueFieldSpecialization_M48605
import P.ExistsMultipleOfEigenvalueMem_M54380
import P.GaloisFamilyEstimate_M09177
import P.RatioMultiplierMono_M87874

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace PureSubobjectMap
variable {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T) {K : Type} [Field K] (r : T.GradedCoefficientSystem K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def dist_le_of_rare_residue_error : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.disjoint_average_norm_dist_bounds

private theorem pow_mul_mem_of_span_mul_le (S : M.Sub ι) : b.disjoint_average_norm_dist_bounds S ∈ T.C ι := (b.pure S).1.1
private theorem matrix_image_le_power (S : M.Sub ι) : b.disjoint_average_norm_dist_bounds S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem residue_error_measure_eq (S : M.Sub ι) : Fin_101.eta_100 (b.dist_le_of_rare_residue_error r S) = Fin_101.eta_100 S :=
  (r.measure_eq_minor_rank _ (b.pow_mul_mem_of_span_mul_le S) (b.matrix_image_le_power S)).trans (b.pure S).2

private theorem scalar_extension_subspace_comparison (S : M.Sub ι) (S' : M.Sub κ) :
    b.dist_le_of_rare_residue_error r (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (b.dist_le_of_rare_residue_error r S).sum_index_submodule (b.dist_le_of_rare_residue_error r S') :=
  (congrArg r.ρ (b.sum_index_submodule S S')).trans (r.bounded_pair_condition_2 _ (b.pow_mul_mem_of_span_mul_le S) (b.matrix_image_le_power S) _ (b.pow_mul_mem_of_span_mul_le S') (b.matrix_image_le_power S'))

private theorem relation_bound_map_int_matrix (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.dist_le_of_rare_residue_error r S).map (cast_int_matrix K t) ≤ b.dist_le_of_rare_residue_error r (S.map (cast_int_matrix ℚ t)) ∧
    r.M.rel (b.dist_le_of_rare_residue_error r (S.map (cast_int_matrix ℚ t))) ((b.dist_le_of_rare_residue_error r S).map (cast_int_matrix K t)) ≤
      T.rel (b.disjoint_average_norm_dist_bounds (S.map (cast_int_matrix ℚ t))) ((b.disjoint_average_norm_dist_bounds S).map t) := by
  have e : (b.dist_le_of_rare_residue_error r S).map (cast_int_matrix K t) = r.ρ ((b.disjoint_average_norm_dist_bounds S).map t) := (r.integer_matrix_condition_1 t _ (b.pow_mul_mem_of_span_mul_le S) (b.matrix_image_le_power S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.relation_image_eq (b.pow_mul_mem_of_span_mul_le _) (b.matrix_image_le_power _) (T.matrix_mem_1 t _ (b.pow_mul_mem_of_span_mul_le S)) ((b.map t S).trans (b.matrix_image_le_power _))).trans_le
    (T.rel_antitone_right_1 _ le_sup_left)

private theorem intersection_rank_eq {S S' : M.Sub ι} (h : b.disjoint_average_norm_dist_bounds (S ⊔ S') = b.disjoint_average_norm_dist_bounds S ⊔ b.disjoint_average_norm_dist_bounds S') :
    Fin_101.eta_100 (b.dist_le_of_rare_residue_error r S ⊓ b.dist_le_of_rare_residue_error r S') = Fin_101.eta_100 (S ⊓ S') := by
  have sup : b.dist_le_of_rare_residue_error r (S ⊔ S') = b.dist_le_of_rare_residue_error r S ⊔ b.dist_le_of_rare_residue_error r S' :=
    (congrArg r.ρ h).trans (r.bounded_pair_condition _ (b.pow_mul_mem_of_span_mul_le S) (b.matrix_image_le_power S) _ (b.pow_mul_mem_of_span_mul_le S') (b.matrix_image_le_power S'))
  have mod := Fin_101.weight_sup_add_weight_inf (b.dist_le_of_rare_residue_error r S) (b.dist_le_of_rare_residue_error r S')
  rw [← sup, b.residue_error_measure_eq, b.residue_error_measure_eq, b.residue_error_measure_eq] at mod
  linarith [Fin_101.weight_sup_add_weight_inf S S']

private theorem matrix_product_ratio_bound (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    Fin_101.eta_100 (M := r.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun j => cast_int_matrix K v j i) (b.dist_le_of_rare_residue_error r (U i))) =
      T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => b.disjoint_average_norm_dist_bounds (U i)) := by
  have mem := Closed_1.block_subobject_mem v fun i => b.pow_mul_mem_of_span_mul_le (U i)
  have le : (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => b.disjoint_average_norm_dist_bounds (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.matrix_image_le_power _)
  rw [← r.measure_eq_minor_rank _ mem le, r.specialized_block_unit_of_reduction v fun i => ⟨b.pow_mul_mem_of_span_mul_le _, b.matrix_image_le_power _⟩, Fin_101.column_gradient_estimate]
  rfl
end PureSubobjectMap

namespace Full_1.Local_1
variable {Z : Full_1} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local_1 P) (r : D.R.T.GradedCoefficientSystem (ZMod P))

private theorem equivariant_action_of_compatibility {a : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.prime_measure_data_1.dist_le_of_rare_residue_error r S) = D.prime_measure_data_1.dist_le_of_rare_residue_error r ((Z.rational_measure_action.act.hom g).app Unit S)) :
    Z.rational_measure_action.EquivariantRankPreservingMap r.M (D.prime_measure_data_1.dist_le_of_rare_residue_error r) a where
  eta_100 := D.prime_measure_data_1.residue_error_measure_eq r
  top := (congrArg r.ρ (D.prime_measure_data_1.image_top_eq_power Z.rep.mass)).trans r.rho_power_eq_top
  act := ha
  pair _ _ hx hx' β β' := D.prime_measure_data_1.intersection_rank_eq r (D.step_bound_le_sup hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, cast_int_matrix (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.prime_measure_data_1.matrix_product_ratio_bound r w _).trans (Eq.trans ?_ (D.prime_measure_data_1.matrix_product_ratio_bound r w _).symm)
    have pow := fun i => D.step_bound_eq_pairing _ (β i) (c.eventual_residue_models_of_filtrations (hx i)).1
    have sum := fun i => D.step_bound_eq_pairing _ (β i) (c.eventual_residue_models_of_filtrations (hx i)).2
    exact (congrArg (fun V => D.R.T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix w V)) (funext pow)).trans
      ((D.specialized_block_unit_condition hP.out c w x β hx).trans (congrArg (fun V => D.R.T.exi_111 (int_102.Sub.is_unit_of_specialized_block_matrix w V)) (funext sum)).symm)

theorem residue_field_specialization_mod_prime : Nonempty (ResidueFieldSpecialization Z.rational_measure_action D.prime_measure_data_1 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.nonempty_graded_system_mod_prime P (D.prime_condition_of_integral_family hP.out)
  obtain ⟨a, h_arg_5614, h_arg_9945⟩ := r.base_preserving_action_on_lattice ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.prime_measure_data_1.dist_le_of_rare_residue_error r S) = D.prime_measure_data_1.dist_le_of_rare_residue_error r ((Z.rational_measure_action.act.hom g).app ι S) := fun g ι _ S =>
    (h_arg_9945 g ι _ (D.prime_measure_data_1.pow_mul_mem_of_span_mul_le S) (D.prime_measure_data_1.matrix_image_le_power S)).trans (congrArg r.ρ (D.average_equivariant hP.out g S))
  exact ⟨{ res := (D.equivariant_action_of_compatibility r (a := ⟨a, h_arg_5614⟩) fun g => act g Unit).lifted_constraint_subspace
           red := D.prime_measure_data_1.dist_le_of_rare_residue_error r
           eventually_exists_bounded_ratio_multiplier_1 := D.prime_measure_data_1.residue_error_measure_eq r
           residue_mem_adjoin _ _ _ := rfl
           specialize_action g ι _ S := (act g ι S).symm
           scalar_extension_subspace_comparison := D.prime_measure_data_1.scalar_extension_subspace_comparison r
           relation_bound_map_int_matrix := D.prime_measure_data_1.relation_bound_map_int_matrix r }⟩
end Full_1.Local_1

end Ari_102
