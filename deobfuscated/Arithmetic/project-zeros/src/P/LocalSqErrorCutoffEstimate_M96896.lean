module

public import P.EvalSumElimEqAlgebraMapMul_M78375

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MeasuredSubspaces_1
open int_102 int_102.Sub Fin_101
variable {R : Type} [CommRing R] {M N : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem matrix_map_of_mul_eq_one {P : Fin_101.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : int_102.Sub.exi_108 (M := P.toint_102) t ⊥ = ⊥ := by
  ext x
  rw [int_102.Sub.mem_matrix_preimage_iff, bot_val, bot_val, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← one_matrix_action (R := R) x, ← h, matrix_mul_action_eq_comp_apply, hx, map_zero], (· ▸ map_zero _)⟩

section MeasurePreservingSubmoduleMap
variable (d : MeasurePreservingSubmoduleMap M N)

theorem transfer_valuation_map [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.transfer_invariant_valuation_predicate κ (A.map t) = (d.transfer_invariant_valuation_predicate ι A).map t := by
  refine (eq_of_le_of_rank_ge (d.map_le t A) ?_).symm
  rw [d.rank_transport_eq, subspace_bound_of_trivial_kernel (matrix_map_of_mul_eq_one (P := M) h),
    subspace_bound_of_trivial_kernel (matrix_map_of_mul_eq_one (P := N) h), d.rank_transport_eq]

theorem transfer_weighted_product {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.transfer_invariant_valuation_predicate (ι × J) (Sub.wei_100 A) = Sub.wei_100 fun j => d.transfer_invariant_valuation_predicate ι (A j) := by
  refine eq_of_le_of_rank_ge ?_ (by simp only [product_dimension_eq_sum, d.rank_transport_eq, le_refl])
  rw [coordinate_product_eq_inf, coordinate_product_eq_inf]
  exact Finset.le_inf fun j _ =>
    ((d.transfer_invariant_valuation_predicate _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end MeasurePreservingSubmoduleMap

section h_arg_1136
variable {b a : M.Sub Unit} {h : b ≤ a}
def exists_field_extension_of_integral (X : (M.interval_rank_measure b a h).Sub ι) : M.Sub ι := exists_prime_le_of_derivative_det_not_mem (CompleteStrictRank.lift X)

theorem map_inf_of_injective (X Y : (M.interval_rank_measure b a h).Sub ι) : exists_field_extension_of_integral (X ⊓ Y) = exists_field_extension_of_integral X ⊓ exists_field_extension_of_integral Y :=
  (congrArg exists_prime_le_of_derivative_det_not_mem (CompleteStrictRank.sum_infinite_places_comap X Y)).trans (descend_relation_inf _ _)

theorem transfer_sup_1 (X Y : (M.interval_rank_measure b a h).Sub ι) : exists_field_extension_of_integral (X ⊔ Y) = exists_field_extension_of_integral X ⊔ exists_field_extension_of_integral Y :=
  (congrArg exists_prime_le_of_derivative_det_not_mem (CompleteStrictRank.lift_sup_1 X Y)).trans (descend_relation_sup _ _)

theorem transfer_top : exists_field_extension_of_integral (⊤ : (M.interval_rank_measure b a h).Sub ι) = a.pow ι :=
  (congrArg exists_prime_le_of_derivative_det_not_mem CompleteStrictRank.exists_uniform_witt_bound).trans (descend_minor_eq_power a)

theorem extension_eq_minor_family : exists_field_extension_of_integral (⊥ : (M.interval_rank_measure b a h).Sub ι) = b.pow ι :=
  (congrArg exists_prime_le_of_derivative_det_not_mem CompleteStrictRank.lift_bot_1).trans (descend_minor_eq_power b)

theorem map_submodule_eq_sup_of_surjective (t : Matrix κ ι R) (X : (M.interval_rank_measure b a h).Sub ι) :
    exists_field_extension_of_integral (X.map t : (M.interval_rank_measure b a h).Sub κ) = (exists_field_extension_of_integral X).map t ⊔ b.pow κ :=
  (congrArg exists_prime_le_of_derivative_det_not_mem (MeasuredSubspaces_1.tensor_hom_ext_1 t X)).trans (by rw [descend_relation_sup, descent_map_int_matrix, descend_minor_eq_power]; rfl)

theorem comap_inf_eq (t : Matrix κ ι R) (X : (M.interval_rank_measure b a h).Sub κ) :
    exists_field_extension_of_integral (X.exi_108 t : (M.interval_rank_measure b a h).Sub ι) = (exists_field_extension_of_integral X).exi_108 t ⊓ a.pow ι :=
  (congrArg exists_prime_le_of_derivative_det_not_mem (MeasuredSubspaces_1.kronecker_submodule_intersection t X)).trans (by rw [descend_relation_inf, descent_preimage_int_matrix, descend_minor_eq_power]; rfl)

theorem power_le_extension_bound (X : (M.interval_rank_measure b a h).Sub ι) : b.pow ι ≤ exists_field_extension_of_integral X :=
  (descend_minor_eq_power b).ge.trans (descend_relation_mono (complementary_rank_le_lift X))

theorem extension_le_pow (X : (M.interval_rank_measure b a h).Sub ι) : exists_field_extension_of_integral X ≤ a.pow ι :=
  (descend_relation_mono (strict_rank_lift_le_complement X)).trans (descend_minor_eq_power a).le

theorem ratio_multiplier_sub_bound (X : (M.interval_rank_measure b a h).Sub ι) : eta_100 X = eta_100 (exists_field_extension_of_integral X) - eta_100 (M := M) (b.pow ι) :=
  (rank_reindex_eq X).trans (by rw [exists_field_extension_of_integral, ← descend_minor_eq_power b, MeasuredSubspaces_1.bounded_ratio_multiplier_limit, MeasuredSubspaces_1.bounded_ratio_multiplier_limit])

theorem lift_quotient_eq_inf_sup (S : M.Sub ι) : exists_field_extension_of_integral (interval_subspace_map h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show exists_prime_le_of_derivative_det_not_mem (CompleteStrictRank.lift (CompleteStrictRank.exists_residue_specialization h (rel_ne_top_of_generic_fiberwise _ _) (S.exi_108 (complexity_select_option R fun i => (i, ()))))) = _
  rw [CompleteStrictRank.specialization_lift_eq, descend_relation_sup, descend_relation_inf, recover_relation_after_option_map, descend_minor_eq_power, descend_minor_eq_power]
end h_arg_1136

variable (C : M.DescendingFiltration)
theorem witt_level_representation_bound (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

def local_sq_error_cutoff_estimate (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.transfer_invariant_valuation_predicate.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteStrictRank.lift X

variable {C} in
theorem power_growth_estimate {X Y : C.transfer_invariant_valuation_predicate.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := CompleteStrictRank.power_growth_estimate

variable {C} in
theorem scheme_lift_unique {X Y : C.transfer_invariant_valuation_predicate.Sub ι} (h : lift C X = lift C Y) : X = Y := CompleteStrictRank.linear_disjointness_of_preserves_independence h

theorem sum_infinite_places_comap (X Y : C.transfer_invariant_valuation_predicate.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := CompleteStrictRank.sum_infinite_places_comap X Y

theorem lift_sup_1 (X Y : C.transfer_invariant_valuation_predicate.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := CompleteStrictRank.lift_sup_1 X Y

theorem exists_uniform_witt_bound : lift C (⊤ : C.transfer_invariant_valuation_predicate.Sub ι) = eval_sum_elim_eq_algebra_map_mul fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  CompleteStrictRank.exists_uniform_witt_bound.trans (minor_power_identity _)

theorem lift_bot_1 : lift C (⊥ : C.transfer_invariant_valuation_predicate.Sub ι) = eval_sum_elim_eq_algebra_map_mul fun j : Fin C.n => (C.c j.succ).pow ι :=
  CompleteStrictRank.lift_bot_1.trans (minor_power_identity _)

theorem lift_rank_filtration (S : M.Sub ι) : lift C (C.filtration_subspace_map ι S) = eval_sum_elim_eq_algebra_map_mul (local_sq_error_cutoff_estimate C S) := by
  ext x
  simp only [lift, DescendingFiltration.mem_filtration_layer_iff, mem_product_iff, local_sq_error_cutoff_estimate]

theorem lift_measure_difference_eq {X : C.transfer_invariant_valuation_predicate.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = eval_sum_elim_eq_algebra_map_mul Y) :
    eta_100 X = ∑ j, (eta_100 (Y j) - eta_100 (M := M) ((C.c j.succ).pow ι)) :=
  (rank_reindex_eq X).trans (by
    rw [show CompleteStrictRank.lift X = eval_sum_elim_eq_algebra_map_mul Y from h, minor_power_identity, rank_bound_indexed_family, rank_bound_indexed_family, Finset.sum_sub_distrib])

theorem local_intersection_error_bound (S T : M.Sub ι) : eta_100 (C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T) =
    ∑ j, (eta_100 (local_sq_error_cutoff_estimate C S j ⊓ local_sq_error_cutoff_estimate C T j) - eta_100 (M := M) ((C.c j.succ).pow ι)) :=
  lift_measure_difference_eq C (by rw [sum_infinite_places_comap, lift_rank_filtration, lift_rank_filtration, ← family_transform_inf])

theorem filtration_inf_compatibility (S T : M.Sub ι) : eta_100 (C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T) =
    ∑ j, eta_100 (interval_subspace_map (witt_level_representation_bound C j) ι S ⊓ interval_subspace_map (witt_level_representation_bound C j) ι T) := by
  rw [local_intersection_error_bound]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ratio_multiplier_sub_bound, map_inf_of_injective, lift_quotient_eq_inf_sup, lift_quotient_eq_inf_sup]; rfl

theorem base_preserving_action_on_lattice {G : Type} [Group G] (a : Fin_101.AdmissibleSubobjectAction G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : Fin_101.AdmissibleSubobjectAction G C.transfer_invariant_valuation_predicate, C.siegel_value_le_of_polynomial_map.is_equivariant_submodule_map a b ∧
      ∀ g ι [Fintype ι] S, CompleteStrictRank.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteStrictRank.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.wei_100 fun j => C.c (f j)) =
      Sub.wei_100 fun j => C.c (f j) := fun g f => by rw [Hom.app_weighted_product]; simp only [h]
  obtain ⟨b, hb⟩ := int_102.AdmissibleSubobjectAction.exists_lift_product_submodule a.toAdmissibleSubobjectAction C.weighted_product_cast_succ (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (rank_reindex_eq _).trans ((congrArg (· - _) ((congrArg eta_100 (hb g ι S)).trans
    (a.eta_100 g _ _))).trans (rank_reindex_eq S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine scheme_lift_unique ((lift_rank_filtration C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (lift_rank_filtration C A).symm).trans (hb g ι _).symm)))
  simp only [map_block_construction, local_sq_error_cutoff_estimate, Hom.app_sup, Hom.app_inf, Hom.map_submodule_pow, h]
  rfl

theorem submodule_invariant_transform (S : M.Sub ι) : eta_100 (C.filtration_subspace_map ι S) = eta_100 S := C.siegel_value_le_of_polynomial_map.rank_transport_eq ι S

theorem complementary_filtration_images {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.filtration_subspace_map Unit X) (C.filtration_subspace_map Unit Y) := by
  have h_mem_2244 : C.filtration_subspace_map Unit X ⊔ C.filtration_subspace_map Unit Y = ⊤ := by
    refine scheme_lift_unique ?_
    rw [lift_sup_1, lift_rank_filtration, lift_rank_filtration, ← block_minor_sup, exists_uniform_witt_bound]
    refine congrArg eval_sum_elim_eq_algebra_map_mul (funext fun j => ?_)
    simp only [local_sq_error_cutoff_estimate, pow_unit_1]
    refine le_antisymm (by simp [witt_level_representation_bound C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := weight_sup_add_weight_inf (M := C.transfer_invariant_valuation_predicate) (C.filtration_subspace_map Unit X) (C.filtration_subspace_map Unit Y)
  have e2 := weight_sup_add_weight_inf (M := M) X Y
  rw [h_mem_2244, submodule_invariant_transform, submodule_invariant_transform, ← C.siegel_value_le_of_polynomial_map.top_valuation_decomposition Unit, C.siegel_value_le_of_polynomial_map.rank_transport_eq] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, bottom_weight_eq_zero] at e2
  exact ⟨disjoint_iff.2 (eq_of_le_of_rank_ge bot_le (by rw [bottom_weight_eq_zero]; linarith)).symm,
    codisjoint_iff.2 h_mem_2244⟩

private theorem dense_null_singletons {L : Type*} [CompleteValuedLattice L] (x : Mri_100 L) : Dense {a | x.exists_computable_theta_level {a} = 0} := by
  have : IsFiniteMeasure (Mri_100.theta_add_two_smul x x) := (Mri_100.torsion_lattice_criterion x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.exists_computable_theta_level)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem filtration_maps_compatible {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hc : ∀ j, Mri_100.filtration_pair_compatible_1 n n' (C.c j)) :
    Mri_100.compatible_ring_filtrations (C.filtration_map_preserves_condition n) (C.filtration_map_preserves_condition n') := by
  refine Mri_100.compatible_of_dense_complements (dense_null_singletons n) fun a ha => ?_
  simp only [DescendingFiltration.filtration_map_preserves_condition]
  exact complementary_filtration_images C (h.is_compl_step_of_mass_zero ha) fun j => (h.com_101 _).1 (hc j) a ha
end MeasuredSubspaces_1

end Ari_102
