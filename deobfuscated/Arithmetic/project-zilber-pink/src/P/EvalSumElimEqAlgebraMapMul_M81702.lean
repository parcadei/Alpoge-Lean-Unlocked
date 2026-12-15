module
public import P.TransferInvariantValuationPredicate_M24813
public import P.BasePowMono_M19577

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem bounded_multiplier_finite_family {J : Type} [Fintype J] (X : J → M.Sub ι) :
    eta_100 (M := M) (int_102.Sub.wei_100 X) = ∑ j, eta_100 (X j) := product_dimension_eq_sum X

theorem bounded_multiplier_reindex (e : κ ≃ ι) (X : M.Sub κ) : eta_100 (M := M) (X.exi_108 (complexity_select_option R e)) = eta_100 X := by
  have hm : (X.exi_108 (complexity_select_option R e)).map (complexity_select_option R e) = X := int_102.Sub.ext fun y => by
    rw [mem_map_reindex_iff]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ mem_selection_preimage_iff.1 hx, fun hy => ⟨_, mem_selection_preimage_iff.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).exi_108 (complexity_select_option R e) = ⊥ := int_102.Sub.ext fun x => by
    rw [mem_selection_preimage_iff, bot_val, bot_val, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [weight_eq_map_add_inf_ker (complexity_select_option R e) (X.exi_108 (complexity_select_option R e)), hm, hk, inf_bot_eq, bottom_weight_eq_zero, add_zero]

namespace DescendingFiltration
variable (C : M.DescendingFiltration)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := int_102.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := int_102.Sub.pow ι (C.c j.succ)
theorem low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := span_insert_one_pow_mono (C.anti j.castSucc_le_succ)

def one_le_valuation_of_integral_ratios (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le_submodule_value (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.one_le_valuation_of_integral_ratios j S := le_sup_right
theorem valuation_ratio_le (j : Fin C.n) (S : M.Sub ι) : C.one_le_valuation_of_integral_ratios j S ≤ C.up ι j := sup_le inf_le_right (C.low_le_up j)
theorem cell_mono_of_ae_le (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.one_le_valuation_of_integral_ratios j S ≤ C.one_le_valuation_of_integral_ratios j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem clamp_eq_self_of_mem {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.one_le_valuation_of_integral_ratios j S = S := by rw [one_le_valuation_of_integral_ratios, inf_eq_left.2 h', sup_eq_left.2 h]
theorem coordinate_projection_idempotent (j : Fin C.n) (S : M.Sub ι) : C.one_le_valuation_of_integral_ratios j (C.one_le_valuation_of_integral_ratios j S) = C.one_le_valuation_of_integral_ratios j S := C.clamp_eq_self_of_mem (C.low_le_submodule_value j S) (C.valuation_ratio_le j S)
theorem coordinate_projection_eq_upper_of_le {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.one_le_valuation_of_integral_ratios j S = C.up ι j := by rw [one_le_valuation_of_integral_ratios, inf_eq_right.2 h, sup_eq_left.2 (C.low_le_up j)]
theorem normalize_eq_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.one_le_valuation_of_integral_ratios j S = C.low ι j := by rw [one_le_valuation_of_integral_ratios, sup_eq_right.2 (inf_le_left.trans h)]
theorem cell_bound_eq_measure_real (j : Fin C.n) (S : M.Sub ι) :
    eta_100 (C.one_le_valuation_of_integral_ratios j S) - eta_100 (C.low ι j) = eta_100 (S ⊓ C.up ι j) - eta_100 (S ⊓ C.low ι j) := by
  have := weight_sup_add_weight_inf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_le_up j)] at this
  rw [one_le_valuation_of_integral_ratios]; linarith

abbrev norm_sum_le_homogeneous_card : Type u := (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc).1
def exists_multiple_of_eigenvalue_mem (ι : Type) : (ι → C.norm_sum_le_homogeneous_card) →ₗ[R] (ι → C.transfer_invariant_valuation_predicate.W) :=
  LinearMap.compLeft ((int_102.Sub.wei_100 fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def eval_sum_elim_eq_algebra_map_mul (ι : Type) (j : Fin C.n) : (ι → C.norm_sum_le_homogeneous_card) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem surjective_quotient_comp_left : Function.Surjective (C.exists_multiple_of_eigenvalue_mem ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem minor_mem_upper_submodule (x : ι → C.norm_sum_le_homogeneous_card) (j : Fin C.n) : C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.up ι j).1 := aeval_mem_submodule_pow.2 fun i => mem_weighted_product_iff.1 (x i).2 j
theorem periodic_relation_of_coefficients (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, mem_weighted_product_iff.2 fun j => aeval_mem_submodule_pow.1 (hy j) i⟩, fun _ => rfl⟩
theorem image_eq_iff_sub_mem_low (x x' : ι → C.norm_sum_le_homogeneous_card) :
    C.exists_multiple_of_eigenvalue_mem ι x = C.exists_multiple_of_eigenvalue_mem ι x' ↔ ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x - C.eval_sum_elim_eq_algebra_map_mul ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine aeval_mem_submodule_pow.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact mem_weighted_product_iff.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (mem_weighted_product_iff.2 fun j => aeval_mem_submodule_pow.1 (h j) i)
omit [Fintype κ] in
theorem lift_action_equivariant (t : Matrix κ ι R) (x : ι → C.norm_sum_le_homogeneous_card) : C.exists_multiple_of_eigenvalue_mem κ (arithmeticAction_1 C.norm_sum_le_homogeneous_card t x) = arithmeticAction_1 C.transfer_invariant_valuation_predicate.W t (C.exists_multiple_of_eigenvalue_mem ι x) := by
  funext k
  change Submodule.Quotient.mk (arithmeticAction_1 C.norm_sum_le_homogeneous_card t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [binary_map_apply_eq_sum, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem projection_action_equivariant (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.norm_sum_le_homogeneous_card) :
    C.eval_sum_elim_eq_algebra_map_mul κ j (arithmeticAction_1 C.norm_sum_le_homogeneous_card t x) = arithmeticAction_1 M.W t (C.eval_sum_elim_eq_algebra_map_mul ι j x) := by
  funext k; simp [eval_sum_elim_eq_algebra_map_mul, binary_map_apply_eq_sum, Finset.sum_apply]

def filtered_section_space (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.transfer_invariant_valuation_predicate.W) :=
  (⨅ j, (C.one_le_valuation_of_integral_ratios j (S j)).1.comap (C.eval_sum_elim_eq_algebra_map_mul ι j)).map (C.exists_multiple_of_eigenvalue_mem ι)
theorem mem_lift_iff_forall (S : Fin C.n → M.Sub ι) (x : ι → C.norm_sum_le_homogeneous_card) :
    C.exists_multiple_of_eigenvalue_mem ι x ∈ C.filtered_section_space S ↔ ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.one_le_valuation_of_integral_ratios j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.one_le_valuation_of_integral_ratios j (S j)).1.sub_mem hy (C.low_le_submodule_value j (S j) ((C.image_eq_iff_sub_mem_low y x).1 e j))
  simpa only [sub_sub_cancel] using this
def exists_common_coordinate_indexing (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem matrix_map_coordinate_mem (S : Fin C.n → M.Sub ι) : int_102.lift_quotient_submodule _ _ (C.filtered_section_space S) =
    ((int_102.Sub.wei_100 fun j => C.one_le_valuation_of_integral_ratios j (S j)).exi_108 (complexity_select_option R (C.exists_common_coordinate_indexing ι))).1 := by
  ext x
  rw [mem_selection_preimage_iff, mem_weighted_product_iff]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.mem_lift_iff_forall S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_weighted_product_iff.2 fun j => aeval_mem_submodule_pow.1 (C.valuation_ratio_le j (S j) (h j)) i
    exact ⟨hu, (C.mem_lift_iff_forall S fun i => ⟨_, hu i⟩).2 h⟩
theorem assembled_submodule_mem (S : Fin C.n → M.Sub ι) : C.filtered_section_space S ∈ C.transfer_invariant_valuation_predicate.D ι := by
  have := ((int_102.Sub.wei_100 fun j => C.one_le_valuation_of_integral_ratios j (S j)).exi_108 (complexity_select_option R (C.exists_common_coordinate_indexing ι))).2
  rw [← C.matrix_map_coordinate_mem] at this
  exact this
def eli_100 (S : Fin C.n → M.Sub ι) : C.transfer_invariant_valuation_predicate.Sub ι := ⟨C.filtered_section_space S, C.assembled_submodule_mem S⟩
theorem mem_combined_iff {S : Fin C.n → M.Sub ι} {x : ι → C.norm_sum_le_homogeneous_card} :
    C.exists_multiple_of_eigenvalue_mem ι x ∈ (C.eli_100 S).1 ↔ ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.one_le_valuation_of_integral_ratios j (S j)).1 := C.mem_lift_iff_forall S x
theorem le_of_eigenvalue_membership {A B : C.transfer_invariant_valuation_predicate.Sub ι} (h : ∀ x, C.exists_multiple_of_eigenvalue_mem ι x ∈ A.1 → C.exists_multiple_of_eigenvalue_mem ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.surjective_quotient_comp_left y
  exact h x hy
theorem admissible_endomorphism_ext {A B : C.transfer_invariant_valuation_predicate.Sub ι} (h : ∀ x, C.exists_multiple_of_eigenvalue_mem ι x ∈ A.1 ↔ C.exists_multiple_of_eigenvalue_mem ι x ∈ B.1) : A = B := le_antisymm (C.le_of_eigenvalue_membership fun x => (h x).1) (C.le_of_eigenvalue_membership fun x => (h x).2)

theorem elimination_bound_mono {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.one_le_valuation_of_integral_ratios j (S j) ≤ C.one_le_valuation_of_integral_ratios j (S' j)) :
    C.eli_100 S ≤ C.eli_100 S' := C.le_of_eigenvalue_membership fun _ hx => C.mem_combined_iff.2 fun j => h j (C.mem_combined_iff.1 hx j)
theorem elimination_bound_congr {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.one_le_valuation_of_integral_ratios j (S j) = C.one_le_valuation_of_integral_ratios j (S' j)) :
    C.eli_100 S = C.eli_100 S' := le_antisymm (C.elimination_bound_mono fun j => (h j).le) (C.elimination_bound_mono fun j => (h j).ge)
theorem elimination_bound_transform (S : Fin C.n → M.Sub ι) : C.eli_100 (fun j => C.one_le_valuation_of_integral_ratios j (S j)) = C.eli_100 S := C.elimination_bound_congr fun j => C.coordinate_projection_idempotent j (S j)
theorem elimination_eq_top_of_contains {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.eli_100 S = ⊤ := top_le_iff.1 <| C.le_of_eigenvalue_membership fun x _ => C.mem_combined_iff.2 fun j => by
  rw [C.coordinate_projection_eq_upper_of_le (h j)]; exact C.minor_mem_upper_submodule x j
theorem elimination_eq_bot_of_low {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.eli_100 S = ⊥ := le_bot_iff.1 <| C.le_of_eigenvalue_membership fun x hx => by
  have e := (C.image_eq_iff_sub_mem_low x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.normalize_eq_low (h j)]; exact C.mem_combined_iff.1 hx j
  show C.exists_multiple_of_eigenvalue_mem ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem common_index_selection_bound (S : Fin C.n → M.Sub ι) :
    CompleteStrictRank.lift (C.eli_100 S) = (int_102.Sub.wei_100 fun j => C.one_le_valuation_of_integral_ratios j (S j)).exi_108 (complexity_select_option R (C.exists_common_coordinate_indexing ι)) :=
  Subtype.ext (C.matrix_map_coordinate_mem S)
private theorem finite_subspace_family_bound (S : Fin C.n → M.Sub ι) :
    eta_100 (M := M) (CompleteStrictRank.lift (C.eli_100 S)) = ∑ j, eta_100 (C.one_le_valuation_of_integral_ratios j (S j)) := by
  rw [C.common_index_selection_bound, bounded_multiplier_reindex, bounded_multiplier_finite_family]

theorem submodule_value_eq_const_family (S : M.Sub ι) : C.filtration_subspace_map ι S = C.eli_100 fun _ => S := by
  refine CompleteStrictRank.linear_disjointness_of_preserves_independence ((int_102.Sub.ext fun x => ?_).trans (C.common_index_selection_bound _).symm)
  rw [C.mem_filtration_layer_iff, mem_selection_preimage_iff, mem_weighted_product_iff]
  exact Iff.rfl

theorem matrix_subspace_rank_bound (S : Fin C.n → M.Sub ι) :
    eta_100 (M := C.transfer_invariant_valuation_predicate) (C.eli_100 S) = ∑ j, (eta_100 (C.one_le_valuation_of_integral_ratios j (S j)) - eta_100 (C.low ι j)) := by
  have hl : ∀ j, C.one_le_valuation_of_integral_ratios j ⊥ = C.low ι j := fun j => C.normalize_eq_low bot_le
  have h0 : eta_100 (M := M) (CompleteStrictRank.lift (⊥ : C.transfer_invariant_valuation_predicate.Sub ι)) = ∑ j, eta_100 (C.low ι j) := by
    rw [← C.elimination_eq_bot_of_low (S := fun _ => ⊥) fun _ => bot_le, C.finite_subspace_family_bound]; simp only [hl]
  have h1 : eta_100 (M := C.transfer_invariant_valuation_predicate) (C.eli_100 S) = (M.rel (CompleteStrictRank.lift (C.eli_100 S)) (CompleteStrictRank.lift (⊥ : C.transfer_invariant_valuation_predicate.Sub
      ι))).toReal := by
    exact (CompleteStrictRank.measure_eq_relative_rank (C.eli_100 S)).trans
      (congrArg (fun X => (M.rel (CompleteStrictRank.lift (C.eli_100 S)) X).toReal) CompleteStrictRank.lift_bot_1.symm)
  have e : eta_100 (M := M) (CompleteStrictRank.lift (C.eli_100 S)) =
      (M.rel (CompleteStrictRank.lift (C.eli_100 S)) (CompleteStrictRank.lift (⊥ : C.transfer_invariant_valuation_predicate.Sub ι))).toReal + eta_100 (M := M) (CompleteStrictRank.lift (⊥
          : C.transfer_invariant_valuation_predicate.Sub ι)) := by
    rw [eta_100, eta_100, M.rel_add bot_le (CompleteStrictRank.power_growth_estimate.2 (bot_le : ⊥ ≤ C.eli_100 S)),
      ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _)]
  rw [Finset.sum_sub_distrib, ← C.finite_subspace_family_bound]; linarith

theorem valuation_bound_inf (S S' : Fin C.n → M.Sub ι) :
    C.eli_100 S ⊓ C.eli_100 S' = C.eli_100 fun j => C.one_le_valuation_of_integral_ratios j (S j) ⊓ C.one_le_valuation_of_integral_ratios j (S' j) := C.admissible_endomorphism_ext fun x => by
  rw [inf_val, Submodule.mem_inf, C.mem_combined_iff, C.mem_combined_iff, C.mem_combined_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.clamp_eq_self_of_mem (le_inf (C.low_le_submodule_value j _) (C.low_le_submodule_value j _)) (inf_le_left.trans
      (C.valuation_ratio_le j _)),
    inf_val, Submodule.mem_inf]

theorem coordinate_bound_sup (S S' : Fin C.n → M.Sub ι) :
    C.eli_100 S ⊔ C.eli_100 S' = C.eli_100 fun j => C.one_le_valuation_of_integral_ratios j (S j) ⊔ C.one_le_valuation_of_integral_ratios j (S' j) := by
  have hc : ∀ j, C.one_le_valuation_of_integral_ratios j (C.one_le_valuation_of_integral_ratios j (S j) ⊔ C.one_le_valuation_of_integral_ratios j (S' j)) = C.one_le_valuation_of_integral_ratios j (S j) ⊔ C.one_le_valuation_of_integral_ratios j (S'
      j) := fun j =>
    C.clamp_eq_self_of_mem (le_sup_of_le_left (C.low_le_submodule_value j _)) (sup_le (C.valuation_ratio_le j _)
        (C.valuation_ratio_le j _))
  refine le_antisymm (sup_le (C.elimination_bound_mono fun j => ?_) (C.elimination_bound_mono fun j => ?_)) (C.le_of_eigenvalue_membership
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.one_le_valuation_of_integral_ratios j (S j)).1 ⊔ (C.one_le_valuation_of_integral_ratios j (S' j)).1 := fun j => by
    rw [← val_sup_1, ← hc]; exact C.mem_combined_iff.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.periodic_relation_of_coefficients a fun j => C.valuation_ratio_le j _ (ha j)
  obtain ⟨z, hz⟩ := C.periodic_relation_of_coefficients b fun j => C.valuation_ratio_le j _ (hb j)
  have : C.exists_multiple_of_eigenvalue_mem ι x = C.exists_multiple_of_eigenvalue_mem ι (y + z) := (C.image_eq_iff_sub_mem_low _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, val_sup_1]
  exact Submodule.add_mem_sup (C.mem_combined_iff.2 fun j => by rw [hy]; exact ha j)
    (C.mem_combined_iff.2 fun j => by rw [hz]; exact hb j)

theorem map_lift_eq_1 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.eli_100 S).map t = C.eli_100 fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.one_le_valuation_of_integral_ratios j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [one_le_valuation_of_integral_ratios, inf_eq_left.2 ((map_monomial_1 t inf_le_right).trans (map_pow_le_pow_1 t _))]
  refine C.admissible_endomorphism_ext fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.surjective_quotient_comp_left z
    rw [← C.lift_action_equivariant, C.image_eq_iff_sub_mem_low] at e
    refine C.mem_combined_iff.2 fun j => ?_
    rw [hc]
    have le : (C.one_le_valuation_of_integral_ratios j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [one_le_valuation_of_integral_ratios, int_102.Sub.subspace_correspondence_map_sup]; exact sup_le_sup_left (map_pow_le_pow_1 t _) _
    have h1 : C.eval_sum_elim_eq_algebra_map_mul κ j (arithmeticAction_1 C.norm_sum_le_homogeneous_card t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.projection_action_equivariant]; exact le ⟨_, C.mem_combined_iff.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.eval_sum_elim_eq_algebra_map_mul κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← val_sup_1, ← hc]; exact C.mem_combined_iff.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw weighted_idempotent_presentation using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.periodic_relation_of_coefficients w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.exists_multiple_of_eigenvalue_mem ι x, C.mem_combined_iff.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.one_le_valuation_of_integral_ratios j (S j)) (hw j)
    · rw [← C.lift_action_equivariant, C.image_eq_iff_sub_mem_low]; intro j
      rw [C.projection_action_equivariant, hx, weighted_idempotent_presentation, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem coordinate_bound_matrix_map (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.eli_100 S).exi_108 t = C.eli_100 fun j => (C.one_le_valuation_of_integral_ratios j (S j)).exi_108 t := by
  have hc : ∀ j, C.one_le_valuation_of_integral_ratios j ((C.one_le_valuation_of_integral_ratios j (S j)).exi_108 t) = (C.one_le_valuation_of_integral_ratios j (S
      j)).exi_108 t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (map_le_iff_le_comap_2.1 ((map_pow_le_pow_1 t _).trans (C.low_le_submodule_value j _))) (C.low_le_up
        j))
  refine C.admissible_endomorphism_ext fun x => ?_
  rw [mem_matrix_preimage_iff, ← C.lift_action_equivariant, C.mem_combined_iff, C.mem_combined_iff]
  refine forall_congr' fun j => ?_
  rw [hc, inf_val, Submodule.mem_inf, C.projection_action_equivariant]
  exact ⟨fun h => ⟨h, C.minor_mem_upper_submodule x j⟩, fun h => h.1⟩

theorem coordinate_sum_submodule (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.one_le_valuation_of_integral_ratios j (S.sum_index_submodule T) = (C.one_le_valuation_of_integral_ratios j S).sum_index_submodule (C.one_le_valuation_of_integral_ratios j T) := by
  simp only [one_le_valuation_of_integral_ratios, up, low, int_102.Sub.pow_sum_index, int_102.Sub.sum_index_submodule_inf, int_102.Sub.sum_index_submodule_sup]

def measure_preserving_transfer_1 : MeasurePreservingSubmoduleMap M C.transfer_invariant_valuation_predicate where
  transfer_invariant_valuation_predicate ι _ := C.filtration_subspace_map ι
  rank_transport_eq ι _ := (C.exists_filtration_transfer ι).choose_spec.1
  top_valuation_decomposition ι _ := (C.exists_filtration_transfer ι).choose_spec.2.1
  map_le t A := by
    rw [submodule_value_eq_const_family, submodule_value_eq_const_family, map_lift_eq_1]
    exact C.elimination_bound_mono fun j => C.cell_mono_of_ae_le j (map_monomial_1 t inf_le_left)
  le_comap t B := by
    rw [submodule_value_eq_const_family, submodule_value_eq_const_family, coordinate_bound_matrix_map]
    refine C.elimination_bound_mono fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (map_le_iff_le_comap_2.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((map_monomial_1 t inf_le_left).trans (map_comap_le_1 t B))
      ((map_monomial_1 t inf_le_right).trans (map_pow_le_pow_1 t _)))
  transfer_sum_index A B := C.admissible_endomorphism_ext fun x => by
    rw [submodule_value_eq_const_family, submodule_value_eq_const_family, submodule_value_eq_const_family, mem_sum_index_submodule_iff, mem_combined_iff]
    simp only [coordinate_sum_submodule, mem_sum_index_submodule_iff, forall_and]
    exact and_congr (C.mem_combined_iff (x := fun i => x (.inl i))).symm (C.mem_combined_iff (x := fun i => x
        (.inr i))).symm

theorem submodule_invariant_transform (S : M.Sub ι) : eta_100 (M := C.transfer_invariant_valuation_predicate) (C.filtration_subspace_map ι S) = eta_100 S := (C.exists_filtration_transfer ι).choose_spec.1 S
theorem filtration_map_top : C.filtration_subspace_map ι ⊤ = ⊤ := (C.exists_filtration_transfer ι).choose_spec.2.1
theorem filtration_map_bot : C.filtration_subspace_map ι ⊥ = ⊥ := by rw [submodule_value_eq_const_family]; exact C.elimination_eq_bot_of_low fun _ => bot_le
theorem transfer_preserves_diagonal_integral : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by
  show eta_100 (⊤ : C.transfer_invariant_valuation_predicate.Sub Unit) = eta_100 (⊤ : M.Sub Unit)
  rw [← C.filtration_map_top, C.submodule_invariant_transform]

end DescendingFiltration
end Fin_101
end Ari_102
