module

public import P.ExistsBoundAfterMatrixMap_M75375
import P.CoordinateSubmoduleRelativeMeasure_M29268
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Fin_101
variable {R : Type} [CommRing R]
theorem distance_axioms_smul (M : Fin_101.{u} R) (c : ℝ≥0) : SubobjectDistanceAxioms M.toint_102 fun A B => c * M.rel A B :=
  FiniteMatrices_1.distance_axioms_smul M.toRelativeSubmoduleMeasure c
theorem strict_measure_scaled (M : Fin_101.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family M.toint_102 (fun A B => c * M.rel A B) (distance_axioms_smul M c)) :=
  FiniteMatrices_1.strict_measure_scaled M c hc _
def small_range_specialization (M : Fin_101.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : Fin_101.{u} R :=
  Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family M.toint_102 (fun A B => c * M.rel A B) (distance_axioms_smul M c))
    (strict_measure_scaled M c hc)
theorem bounded_ratio_of_smul (M : Fin_101.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    eta_100 (M := M.small_range_specialization c hc) S = c * eta_100 S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end Fin_101

namespace CompleteStrictRank
variable {R : Type} [CommRing R] (M : CompleteStrictRank.{u} R) {κ : Type} [Fintype κ] (A B : M.toint_102.Sub κ)
  (hBA : B ≤ A)
theorem distance_axioms_product_index : SubobjectDistanceAxioms (int_102.sq_le_sum_norm_pow_sq A B hBA) fun S T =>
    M.rel (⟨int_102.lift_quotient_submodule A B S.1, S.2⟩ : M.toint_102.Sub (_ × κ)) ⟨int_102.lift_quotient_submodule A B T.1, T.2⟩ :=
  FiniteMatrices_1.distance_axioms_product_index M.toRelativeSubmoduleMeasure A B hBA
theorem quotient_lift_compatibility (h : M.rel A B ≠ ∞) : StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.sq_le_sum_norm_pow_sq A B hBA) (fun S T =>
    M.rel (⟨int_102.lift_quotient_submodule A B S.1, S.2⟩ : M.toint_102.Sub (_ × κ)) ⟨int_102.lift_quotient_submodule A B T.1, T.2⟩)
    (distance_axioms_product_index M A B hBA)) :=
  FiniteMatrices_1.quotient_lift_compatibility M A B hBA h _
def sq_le_sum_norm_pow_sq (h : M.rel A B ≠ ∞) : Fin_101.{u} R := Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.sq_le_sum_norm_pow_sq A B hBA) (fun S T =>
    M.rel (⟨int_102.lift_quotient_submodule A B S.1, S.2⟩ : M.toint_102.Sub (_ × κ)) ⟨int_102.lift_quotient_submodule A B T.1, T.2⟩)
    (distance_axioms_product_index M A B hBA))
  (quotient_lift_compatibility M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : M.toint_102.Sub (ι × κ) := int_102.product_index_submodule (hBA := hBA) S
def exists_residue_specialization (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toint_102.Sub (ι × κ)) : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι :=
  int_102.induced_submodule_of_product hBA X
theorem quotient_relation_eq_lift_relation (S T : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) :
    (M.sq_le_sum_norm_pow_sq A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem power_growth_estimate {S T : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := int_102.subobject_map_le_iff
theorem linear_disjointness_of_preserves_independence : Function.Injective (lift : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (power_growth_estimate.1 e.le) (power_growth_estimate.1 e.ge)
theorem sum_infinite_places_comap (S T : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  int_102.product_index_inf S T
theorem lift_sup_1 (S T : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  int_102.product_index_sup S T
theorem exists_uniform_witt_bound : lift (⊤ : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) = A.exists_complementary_rank_minor ι := int_102.subspace_minor_left
theorem lift_bot_1 : lift (⊥ : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) = B.exists_complementary_rank_minor ι := int_102.subspace_minor_right
open Classical in
theorem tensor_hom_ext_1 (t : Matrix ι' ι R) (S : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) :
    lift (S.map t : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.exists_complementary_rank_minor ι' := int_102.product_index_map t S
open Classical in
theorem kronecker_submodule_intersection (t : Matrix ι' ι R) (S : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι') :
    lift (S.exi_108 t : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) =
    (lift S).exi_108 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.exists_complementary_rank_minor ι :=
  int_102.product_index_preimage t S
theorem specialization_lift_eq (X : M.toint_102.Sub (ι × κ)) : lift (exists_residue_specialization hBA h X) = X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι :=
  int_102.complementary_projection_eq_inf_sup X
theorem residue_specialization_mono {X Y : M.toint_102.Sub (ι × κ)} (l : X ≤ Y) : exists_residue_specialization hBA h X ≤ exists_residue_specialization hBA h Y :=
  int_102.induced_submodule_mono l
theorem measure_eq_relative_rank (S : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : Fin_101.eta_100 S = (M.rel (lift S) (B.exists_complementary_rank_minor ι)).toReal :=
  congrArg (fun X => (M.rel (lift S) X).toReal) lift_bot_1
end CompleteStrictRank

namespace Fin_101
variable {R : Type} [CommRing R] (M : Fin_101.{u} R)
structure DescendingFiltration where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
private theorem DescendingFiltration.step_succ_le_step (C : M.DescendingFiltration) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
theorem DescendingFiltration.weighted_product_cast_succ (C : M.DescendingFiltration) : (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.succ) ≤
    int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc := int_102.Sub.weighted_product_mono C.step_succ_le_step
def DescendingFiltration.transfer_invariant_valuation_predicate (C : M.DescendingFiltration) : Fin_101.{u} R :=
  M.toCompleteStrictRank.sq_le_sum_norm_pow_sq (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc) (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.succ)
    C.weighted_product_cast_succ (rel_ne_top_of_generic_fiberwise _ _)
private def DescendingFiltration.compact_product_measure_estimate (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  FiniteMatrices_1.eval_sum_elim_eq_algebra_map_mul fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem DescendingFiltration.tail_minor_le_product_measure (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.succ).exists_complementary_rank_minor ι ≤ C.compact_product_measure_estimate S := by
  rw [← FiniteMatrices_1.product_pow_eq_pow_product]
  exact FiniteMatrices_1.block_det_bound_mono fun j => le_sup_right
private theorem DescendingFiltration.minor_le_head_minor (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    C.compact_product_measure_estimate S ≤ (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc).exists_complementary_rank_minor ι := by
  rw [← FiniteMatrices_1.product_pow_eq_pow_product]
  exact FiniteMatrices_1.block_det_bound_mono fun j => sup_le inf_le_right (int_102.Sub.span_insert_one_pow_mono (C.step_succ_le_step j))
private theorem DescendingFiltration.compact_product_measure_retraction (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteStrictRank.lift (CompleteStrictRank.exists_residue_specialization C.weighted_product_cast_succ (rel_ne_top_of_generic_fiberwise _ _) (C.compact_product_measure_estimate S)) = C.compact_product_measure_estimate S :=
  FiniteMatrices_1.product_index_induced_eq_self (C.tail_minor_le_product_measure S) (C.minor_le_head_minor S)
private theorem DescendingFiltration.relative_measure_to_real (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.compact_product_measure_estimate S) ((int_102.Sub.wei_100 fun j : Fin C.n => C.c j.succ).exists_complementary_rank_minor ι)).toReal = eta_100 S := by
  rw [DescendingFiltration.compact_product_measure_estimate, ← FiniteMatrices_1.product_pow_eq_pow_product, FiniteMatrices_1.rel_blocks_eq_sum,
    ENNReal.toReal_sum fun j _ => rel_ne_top_of_generic_fiberwise _ _]
  rw [Finset.sum_congr rfl fun j _ =>
    FiniteMatrices_1.inf_measure_difference S (int_102.Sub.span_insert_one_pow_mono (C.step_succ_le_step j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k => eta_100 (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k => eta_100 (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, bottom_weight_eq_zero] at *
  linarith
theorem DescendingFiltration.exists_filtration_transfer (C : M.DescendingFiltration) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.transfer_invariant_valuation_predicate.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ int_102.lift_quotient_submodule _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ int_102.Sub.pow ι (C.c j.castSucc) ⊔ int_102.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => CompleteStrictRank.exists_residue_specialization (M := M.toCompleteStrictRank) C.weighted_product_cast_succ (rel_ne_top_of_generic_fiberwise _ _) (C.compact_product_measure_estimate S), fun S T l =>
    CompleteStrictRank.residue_specialization_mono (FiniteMatrices_1.block_det_bound_mono fun j => sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S => ?_, ?_, fun S x => ?_⟩
  · erw [val_eq_ratio_multiplier, val_eq_ratio_multiplier, CompleteStrictRank.measure_eq_relative_rank, C.compact_product_measure_retraction, C.relative_measure_to_real]
  · apply CompleteStrictRank.linear_disjointness_of_preserves_independence
    erw [C.compact_product_measure_retraction, CompleteStrictRank.exists_uniform_witt_bound, DescendingFiltration.compact_product_measure_estimate, ← FiniteMatrices_1.product_pow_eq_pow_product]
    simp [int_102.Sub.span_insert_one_pow_mono, C.step_succ_le_step]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.compact_product_measure_retraction S))).trans FiniteMatrices_1.mem_product_iff
def DescendingFiltration.filtration_subspace_map (C : M.DescendingFiltration) (ι : Type) [Fintype ι] : M.Sub ι →o C.transfer_invariant_valuation_predicate.Sub ι :=
  (C.exists_filtration_transfer ι).choose
def DescendingFiltration.filtration_map_preserves_condition (C : M.DescendingFiltration) (x : M.F) : C.transfer_invariant_valuation_predicate.F :=
  Mri_100.ultraproduct_order_hom_transfer (C.filtration_subspace_map Unit) (C.exists_filtration_transfer Unit).choose_spec.1
    (C.exists_filtration_transfer Unit).choose_spec.2.1 x
theorem DescendingFiltration.mem_filtration_layer_iff (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (CompleteStrictRank.lift (C.filtration_subspace_map ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ int_102.Sub.pow ι (C.c j.castSucc) ⊔ int_102.Sub.pow ι (C.c j.succ)).1 :=
  (C.exists_filtration_transfer ι).choose_spec.2.2 S x
private theorem DescendingFiltration.lift_rank_filtration (C : M.DescendingFiltration) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteStrictRank.lift (C.filtration_subspace_map ι S) = C.compact_product_measure_estimate S :=
  int_102.Sub.ext fun x => (C.mem_filtration_layer_iff S x).trans FiniteMatrices_1.mem_product_iff.symm
theorem DescendingFiltration.map_filtration_subspace_le (C : M.DescendingFiltration) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (A : M.Sub ι) :
    (C.filtration_subspace_map ι A).map t ≤ C.filtration_subspace_map κ (A.map t) := by
  refine CompleteStrictRank.power_growth_estimate.1 ?_
  erw [CompleteStrictRank.tensor_hom_ext_1, C.lift_rank_filtration, C.lift_rank_filtration]
  exact sup_le ((FiniteMatrices_1.det_minor_map_le t _).trans (FiniteMatrices_1.block_det_bound_mono fun j =>
    FiniteMatrices_1.map_inf_sup_le t A _ _)) (C.tail_minor_le_product_measure _)
theorem DescendingFiltration.filtration_matrix_map_le (C : M.DescendingFiltration) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (B : M.Sub κ) :
    C.filtration_subspace_map ι (B.exi_108 t) ≤ (C.filtration_subspace_map κ B).exi_108 t := by
  refine CompleteStrictRank.power_growth_estimate.1 ?_
  erw [CompleteStrictRank.kronecker_submodule_intersection, C.lift_rank_filtration, C.lift_rank_filtration]
  refine le_inf ((int_102.Sub.map_comap_galois_connection _).le_u ((FiniteMatrices_1.det_minor_map_le t _).trans
    (FiniteMatrices_1.block_det_bound_mono fun j => (FiniteMatrices_1.map_inf_sup_le t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((int_102.Sub.map_comap_galois_connection t).l_u_le B)) _))))
    (C.minor_le_head_minor _)
theorem DescendingFiltration.filtration_map_sum (C : M.DescendingFiltration) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) :
    C.filtration_subspace_map (ι ⊕ κ) (A.sum_index_submodule B) = (C.filtration_subspace_map ι A).sum_index_submodule (C.filtration_subspace_map κ B) := by
  refine CompleteStrictRank.linear_disjointness_of_preserves_independence (int_102.Sub.ext fun x => (C.mem_filtration_layer_iff _ x).trans ?_)
  erw [FiniteMatrices_1.mem_product_index_submodule, C.mem_filtration_layer_iff, C.mem_filtration_layer_iff]
  simp only [FiniteMatrices_1.sum_index_interval_eq, int_102.Sub.mem_sum_index_submodule_iff, forall_and]
end Fin_101

namespace Fin_101
variable {R : Type} [CommRing R]
open MetricCone
structure MeasurePreservingSubmoduleMap (M N : Fin_101.{u} R) where
  transfer_invariant_valuation_predicate : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  rank_transport_eq : ∀ ι [Fintype ι] (A : M.Sub ι), eta_100 (transfer_invariant_valuation_predicate ι A) = eta_100 A
  top_valuation_decomposition : ∀ ι [Fintype ι], transfer_invariant_valuation_predicate ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (transfer_invariant_valuation_predicate ι A).map t ≤ transfer_invariant_valuation_predicate κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    transfer_invariant_valuation_predicate ι (B.exi_108 t) ≤ (transfer_invariant_valuation_predicate κ B).exi_108 t
  transfer_sum_index : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    transfer_invariant_valuation_predicate (ι ⊕ κ) (A.sum_index_submodule B) = (transfer_invariant_valuation_predicate ι A).sum_index_submodule (transfer_invariant_valuation_predicate κ B)
def MeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit {M N : Fin_101.{u} R} (d : MeasurePreservingSubmoduleMap M N) (x : M.F) : N.F :=
  Mri_100.ultraproduct_order_hom_transfer (d.transfer_invariant_valuation_predicate Unit) (d.rank_transport_eq Unit) (d.top_valuation_decomposition Unit) x
structure CompatibleMeasureSubspaces {M N : Fin_101.{u} R} (d : MeasurePreservingSubmoduleMap M N) (V : M.F) (V' : N.F) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations (d.adjoint_sub_eq_smul_imaginary_unit V) V'
  the_104 : ∀ x, Mri_100.weighted_witt_matrix_condition (d.adjoint_sub_eq_smul_imaginary_unit V) V' (d.adjoint_sub_eq_smul_imaginary_unit x)
  independent_sum_matrix_estimate : ∀ x, matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit V) = matrix_family_bilinear_form x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.adjoint_sub_eq_smul_imaginary_unit x) (d.adjoint_sub_eq_smul_imaginary_unit y)))
def DescendingFiltration.siegel_value_le_of_polynomial_map {M : Fin_101.{u} R} (C : M.DescendingFiltration) : MeasurePreservingSubmoduleMap M C.transfer_invariant_valuation_predicate where
  transfer_invariant_valuation_predicate ι _ := C.filtration_subspace_map ι
  rank_transport_eq ι _ := fun A =>
    (val_eq_ratio_multiplier _).symm.trans (((C.exists_filtration_transfer ι).choose_spec.1 A).trans (val_eq_ratio_multiplier A))
  top_valuation_decomposition ι _ := (C.exists_filtration_transfer ι).choose_spec.2.1
  map_le := C.map_filtration_subspace_le
  le_comap := C.filtration_matrix_map_le
  transfer_sum_index := C.filtration_map_sum
theorem DescendingFiltration.induced_map_apply {M : Fin_101.{u} R} (C : M.DescendingFiltration) (x : M.F) : 
    C.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit x = C.filtration_map_preserves_condition x := rfl
def MeasurePreservingSubmoduleMap.comp {M N P : Fin_101.{u} R} (e : MeasurePreservingSubmoduleMap N P) (d : MeasurePreservingSubmoduleMap M N) : MeasurePreservingSubmoduleMap M P where
  transfer_invariant_valuation_predicate ι _ := (e.transfer_invariant_valuation_predicate ι).comp (d.transfer_invariant_valuation_predicate ι)
  rank_transport_eq ι _ A := (e.rank_transport_eq ι _).trans (d.rank_transport_eq ι A)
  top_valuation_decomposition ι _ := (congrArg (e.transfer_invariant_valuation_predicate ι) (d.top_valuation_decomposition ι)).trans (e.top_valuation_decomposition ι)
  map_le t A := (e.map_le t _).trans ((e.transfer_invariant_valuation_predicate _).monotone (d.map_le t A))
  le_comap t B := ((e.transfer_invariant_valuation_predicate _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  transfer_sum_index A B := (congrArg (e.transfer_invariant_valuation_predicate _) (d.transfer_sum_index A B)).trans (e.transfer_sum_index _ _)
theorem MeasurePreservingSubmoduleMap.filtration_map_comp {M N P : Fin_101.{u} R} (e : MeasurePreservingSubmoduleMap N P) (d : MeasurePreservingSubmoduleMap M N) (x : M.F) :
    (e.comp d).adjoint_sub_eq_smul_imaginary_unit x = e.adjoint_sub_eq_smul_imaginary_unit (d.adjoint_sub_eq_smul_imaginary_unit x) := rfl
def MeasurePreservingSubmoduleMap.is_equivariant_submodule_map {M N : Fin_101.{u} R} (d : MeasurePreservingSubmoduleMap M N) {G : Type} [Group G] (a : AdmissibleSubobjectAction G M)
    (b : AdmissibleSubobjectAction G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.transfer_invariant_valuation_predicate ι ((a.hom g).app ι A) = (b.hom g).app ι (d.transfer_invariant_valuation_predicate ι A)

def interval_rank_measure (M : Fin_101.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : Fin_101.{u} R :=
  M.toCompleteStrictRank.sq_le_sum_norm_pow_sq a b h (rel_ne_top_of_generic_fiberwise _ _)
theorem coordinate_submodule_relative_measure {J : Type} [Fintype J] (M : J → Fin_101.{u} R) :
    SubobjectDistanceAxioms (int_102.wei_100 fun j => (M j).toint_102)
    fun A B => ∑ j, (M j).rel (int_102.weighted_product_component A j) (int_102.weighted_product_component B j) := FiniteMatrices_1.coordinate_submodule_relative_measure M
theorem coordinate_submodule_quotient_compatibility {J : Type} [Fintype J] (M : J → Fin_101.{u} R) :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.wei_100 fun j => (M j).toint_102)
    (fun A B => ∑ j, (M j).rel (int_102.weighted_product_component A j) (int_102.weighted_product_component B j)) (coordinate_submodule_relative_measure M)) :=
  FiniteMatrices_1.coordinate_submodule_quotient_compatibility M _
def wei_100 {J : Type} [Fintype J] (M : J → Fin_101.{u} R) : Fin_101.{u} R :=
  Fin_101.reindex_bounded_family (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.wei_100 fun j => (M j).toint_102)
    (fun A B => ∑ j, (M j).rel (int_102.weighted_product_component A j) (int_102.weighted_product_component B j)) (coordinate_submodule_relative_measure M)) (coordinate_submodule_quotient_compatibility M)
def interval_subspace_map {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.interval_rank_measure b a h).Sub ι where
  toFun S := CompleteStrictRank.exists_residue_specialization h (rel_ne_top_of_generic_fiberwise _ _) (S.exi_108 (complexity_select_option R fun i => (i, ())))
  monotone' _ _ l := CompleteStrictRank.residue_specialization_mono ((int_102.Sub.map_comap_galois_connection _).monotone_u l)
private theorem lift_interval_subspace_map {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) : CompleteStrictRank.lift (interval_subspace_map h ι S) = FiniteMatrices_1.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  FiniteMatrices_1.product_index_induced_up h S
theorem measure_inf_pow_difference {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) :
    eta_100 (interval_subspace_map h ι S) = eta_100 (S ⊓ a.pow ι) - eta_100 (S ⊓ b.pow ι) := by
  erw [CompleteStrictRank.measure_eq_relative_rank, lift_interval_subspace_map, ← FiniteMatrices_1.pow_le_next_growth, FiniteMatrices_1.relative_measure_up,
    FiniteMatrices_1.inf_measure_difference S (int_102.Sub.span_insert_one_pow_mono h)]
theorem interval_subspace_val_sub_le {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (interval_subspace_map h Unit S) - val (interval_subspace_map h Unit T) ≤ 1 * (val S - val T) := by
  simp only [val_eq_ratio_multiplier, measure_inf_pow_difference, one_mul]
  have h1 := weight_sup_add_weight_inf T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [subspace_measure_strict_mono.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    subspace_measure_strict_mono.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem interval_subspace_map_top {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    interval_subspace_map h ι ⊤ = ⊤ :=
  CompleteStrictRank.linear_disjointness_of_preserves_independence (by
    erw [lift_interval_subspace_map, CompleteStrictRank.exists_uniform_witt_bound, top_inf_eq, sup_eq_left.2 (int_102.Sub.span_insert_one_pow_mono h),
      FiniteMatrices_1.pow_le_next_growth])
theorem interval_map_bot {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    interval_subspace_map h ι ⊥ = ⊥ :=
  CompleteStrictRank.linear_disjointness_of_preserves_independence (by
    erw [lift_interval_subspace_map, CompleteStrictRank.lift_bot_1, bot_inf_eq, bot_sup_eq, FiniteMatrices_1.pow_le_next_growth])
def interval_rank_projection {M : Fin_101.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.interval_rank_measure b a h).F :=
  Mri_100.map_filtration (interval_subspace_map h Unit) 1 (interval_subspace_val_sub_le h) (interval_subspace_map_top h Unit) (interval_map_bot h Unit) x
end Fin_101

end Ari_102
