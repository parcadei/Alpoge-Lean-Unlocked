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
    eta_100 (M := M) (int_102.Sub.wei_100 X) = ∑ j, eta_100 (X j) := by
  classical
  have key : ∀ s : Finset J, eta_100 (M := M) (int_102.Sub.wei_100 fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, eta_100 (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bottom_weight_eq_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, weight_eq_map_add_inf_ker (complexity_select_option R fun i => (i, j))]
      congr 2
      · refine ext_apply_of_mem fun y => ?_
        simp only [mem_map_reindex_iff, mem_weighted_product_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine ext_apply_of_mem fun x => ?_
        simp only [mem_inf_iff_1, mem_weighted_product_iff, mem_selection_preimage_iff, mem_bot_of_empty_variables]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, mem_bot_of_empty_variables] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem bounded_multiplier_reindex (e : κ ≃ ι) (X : M.Sub κ) : eta_100 (M := M) (X.exi_108 (complexity_select_option R e)) = eta_100 X := by
  rw [weight_eq_map_add_inf_ker (complexity_select_option R e)]
  have h₁ : (X.exi_108 (complexity_select_option R e)).map (complexity_select_option R e) = X := ext_apply_of_mem fun y => by
    simp only [mem_map_reindex_iff, mem_selection_preimage_iff]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.exi_108 (complexity_select_option R e) ⊓ int_102.Sub.exi_108 (complexity_select_option R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot_of_empty_variables.2 <| by
    have : x ∘ e = 0 := mem_bot_of_empty_variables.1 (mem_selection_preimage_iff.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, bottom_weight_eq_zero, add_zero]

namespace DescendingFiltration
variable (C : M.DescendingFiltration)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := int_102.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := int_102.Sub.pow ι (C.c j.succ)
theorem low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := span_insert_one_pow_mono (C.anti j.castSucc_lt_succ.le)

def one_le_valuation_of_integral_ratios (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le_submodule_value (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.one_le_valuation_of_integral_ratios j S := le_sup_right
theorem valuation_ratio_le (j : Fin C.n) (S : M.Sub ι) : C.one_le_valuation_of_integral_ratios j S ≤ C.up ι j := sup_le inf_le_right (C.low_le_up j)
theorem cell_mono_of_ae_le (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.one_le_valuation_of_integral_ratios j S ≤ C.one_le_valuation_of_integral_ratios j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem clamp_eq_self_of_mem {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.one_le_valuation_of_integral_ratios j S = S := by
  rw [one_le_valuation_of_integral_ratios, inf_eq_left.2 h', sup_eq_left.2 h]
theorem coordinate_projection_idempotent (j : Fin C.n) (S : M.Sub ι) : C.one_le_valuation_of_integral_ratios j (C.one_le_valuation_of_integral_ratios j S) = C.one_le_valuation_of_integral_ratios j S :=
  C.clamp_eq_self_of_mem (C.low_le_submodule_value j S) (C.valuation_ratio_le j S)
theorem coordinate_projection_eq_upper_of_le {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.one_le_valuation_of_integral_ratios j S = C.up ι j := by
  rw [one_le_valuation_of_integral_ratios, inf_eq_right.2 h, sup_eq_left.2 (C.low_le_up j)]
theorem normalize_eq_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.one_le_valuation_of_integral_ratios j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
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
theorem surjective_quotient_comp_left : Function.Surjective (C.exists_multiple_of_eigenvalue_mem ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem minor_mem_upper_submodule (x : ι → C.norm_sum_le_homogeneous_card) (j : Fin C.n) : C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.up ι j).1 :=
  aeval_mem_submodule_pow.2 fun i => mem_weighted_product_iff.1 (x i).2 j
theorem periodic_relation_of_coefficients (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, mem_weighted_product_iff.2 fun j => aeval_mem_submodule_pow.1 (hy j) i⟩, fun _ => rfl⟩
theorem image_eq_iff_sub_mem_low (x x' : ι → C.norm_sum_le_homogeneous_card) :
    C.exists_multiple_of_eigenvalue_mem ι x = C.exists_multiple_of_eigenvalue_mem ι x' ↔ ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x - C.eval_sum_elim_eq_algebra_map_mul ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, aeval_mem_submodule_pow]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact mem_weighted_product_iff
omit [Fintype κ] in
theorem lift_action_equivariant (t : Matrix κ ι R) (x : ι → C.norm_sum_le_homogeneous_card) : C.exists_multiple_of_eigenvalue_mem κ (arithmeticAction_1 C.norm_sum_le_homogeneous_card t x) = arithmeticAction_1 C.transfer_invariant_valuation_predicate.W t (C.exists_multiple_of_eigenvalue_mem ι x) := by
  funext k
  simp only [binary_map_apply_eq_sum]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem projection_action_equivariant (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.norm_sum_le_homogeneous_card) :
    C.eval_sum_elim_eq_algebra_map_mul κ j (arithmeticAction_1 C.norm_sum_le_homogeneous_card t x) = arithmeticAction_1 M.W t (C.eval_sum_elim_eq_algebra_map_mul ι j x) := by
  funext k
  simp [eval_sum_elim_eq_algebra_map_mul, binary_map_apply_eq_sum]

def filtered_section_space (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.transfer_invariant_valuation_predicate.W) :=
  (⨅ j, (C.one_le_valuation_of_integral_ratios j (S j)).1.comap (C.eval_sum_elim_eq_algebra_map_mul ι j)).map (C.exists_multiple_of_eigenvalue_mem ι)
theorem mem_lift_iff_forall (S : Fin C.n → M.Sub ι) (x : ι → C.norm_sum_le_homogeneous_card) :
    C.exists_multiple_of_eigenvalue_mem ι x ∈ C.filtered_section_space S ↔ ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.one_le_valuation_of_integral_ratios j (S j)).1 := by
  simp only [filtered_section_space, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.low_le_submodule_value j (S j) ((C.image_eq_iff_sub_mem_low x' x).1 e j))
def exists_common_coordinate_indexing (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem matrix_map_coordinate_mem (S : Fin C.n → M.Sub ι) : int_102.lift_quotient_submodule _ _ (C.filtered_section_space S) =
    ((int_102.Sub.wei_100 fun j => C.one_le_valuation_of_integral_ratios j (S j)).exi_108 (complexity_select_option R (C.exists_common_coordinate_indexing ι))).1 := by
  ext x
  rw [mem_selection_preimage_iff, mem_weighted_product_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.mem_lift_iff_forall S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_weighted_product_iff.2 fun j => aeval_mem_submodule_pow.1 (C.valuation_ratio_le j _ (hx j)) i
    exact ⟨h, (C.mem_lift_iff_forall S fun i => ⟨_, h i⟩).2 hx⟩
theorem assembled_submodule_mem (S : Fin C.n → M.Sub ι) : C.filtered_section_space S ∈ C.transfer_invariant_valuation_predicate.D ι := by
  change int_102.lift_quotient_submodule _ _ (C.filtered_section_space S) ∈ M.D _
  rw [matrix_map_coordinate_mem]
  exact Subtype.property _
def eli_100 (S : Fin C.n → M.Sub ι) : C.transfer_invariant_valuation_predicate.Sub ι := ⟨C.filtered_section_space S, C.assembled_submodule_mem S⟩
theorem mem_combined_iff {S : Fin C.n → M.Sub ι} {x : ι → C.norm_sum_le_homogeneous_card} :
    C.exists_multiple_of_eigenvalue_mem ι x ∈ (C.eli_100 S).1 ↔ ∀ j, C.eval_sum_elim_eq_algebra_map_mul ι j x ∈ (C.one_le_valuation_of_integral_ratios j (S j)).1 := C.mem_lift_iff_forall S x
theorem le_of_eigenvalue_membership {A B : C.transfer_invariant_valuation_predicate.Sub ι} (h : ∀ x, C.exists_multiple_of_eigenvalue_mem ι x ∈ A.1 → C.exists_multiple_of_eigenvalue_mem ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.surjective_quotient_comp_left z
  exact h x hz
theorem admissible_endomorphism_ext {A B : C.transfer_invariant_valuation_predicate.Sub ι} (h : ∀ x, C.exists_multiple_of_eigenvalue_mem ι x ∈ A.1 ↔ C.exists_multiple_of_eigenvalue_mem ι x ∈ B.1) : A = B :=
  le_antisymm (C.le_of_eigenvalue_membership fun x => (h x).1) (C.le_of_eigenvalue_membership fun x => (h x).2)

theorem elimination_bound_mono {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.one_le_valuation_of_integral_ratios j (S j) ≤ C.one_le_valuation_of_integral_ratios j (S' j)) :
    C.eli_100 S ≤ C.eli_100 S' := C.le_of_eigenvalue_membership fun _ hx => C.mem_combined_iff.2 fun j => h j (C.mem_combined_iff.1 hx j)
theorem elimination_bound_congr {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.one_le_valuation_of_integral_ratios j (S j) = C.one_le_valuation_of_integral_ratios j (S' j)) :
    C.eli_100 S = C.eli_100 S' := le_antisymm (C.elimination_bound_mono fun j => (h j).le) (C.elimination_bound_mono fun j => (h j).ge)
theorem elimination_bound_transform (S : Fin C.n → M.Sub ι) : C.eli_100 (fun j => C.one_le_valuation_of_integral_ratios j (S j)) = C.eli_100 S :=
  C.elimination_bound_congr fun j => C.coordinate_projection_idempotent j _
theorem elimination_eq_top_of_contains {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.eli_100 S = ⊤ :=
  top_unique (C.le_of_eigenvalue_membership fun x _ => C.mem_combined_iff.2 fun j => C.coordinate_projection_eq_upper_of_le (h j) ▸ C.minor_mem_upper_submodule x j)
theorem elimination_eq_bot_of_low {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.eli_100 S = ⊥ :=
  bot_unique (C.le_of_eigenvalue_membership fun x hx => mem_bot_of_empty_variables.2 <| by
    rw [← (C.exists_multiple_of_eigenvalue_mem ι).map_zero, image_eq_iff_sub_mem_low]
    intro j
    simpa [C.normalize_eq_low (h j)] using C.mem_combined_iff.1 hx j)

theorem submodule_value_eq_const_family (S : M.Sub ι) : C.filtration_subspace_map ι S = C.eli_100 fun _ => S := C.admissible_endomorphism_ext fun x => by
  have h := (C.exists_filtration_transfer ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [mem_combined_iff]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem matrix_subspace_rank_bound (S : Fin C.n → M.Sub ι) :
    eta_100 (M := C.transfer_invariant_valuation_predicate) (C.eli_100 S) = ∑ j, (eta_100 (C.one_le_valuation_of_integral_ratios j (S j)) - eta_100 (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨int_102.lift_quotient_submodule _ _ (C.eli_100 T).1, (C.eli_100 T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (int_102.Sub.wei_100 fun j => C.one_le_valuation_of_integral_ratios j (T j)).exi_108 (complexity_select_option R (C.exists_common_coordinate_indexing ι)) := fun T => Subtype.ext (C.matrix_map_coordinate_mem T)
  rw [eta_100, ← C.elimination_eq_bot_of_low (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨int_102.lift_quotient_submodule _ _ (C.eli_100 S).1, (C.eli_100 S).2⟩
    ⟨int_102.lift_quotient_submodule _ _ (C.eli_100 (C.low ι)).1, (C.eli_100 (C.low ι)).2⟩).toReal = _
  simp only [e, C.normalize_eq_low le_rfl]
  rw [relative_rank_eq_sub (monotone_setoid_comap _ (weighted_product_mono fun j => C.low_le_submodule_value j _)), bounded_multiplier_reindex, bounded_multiplier_reindex,
    bounded_multiplier_finite_family, bounded_multiplier_finite_family, Finset.sum_sub_distrib]

theorem valuation_bound_inf (S S' : Fin C.n → M.Sub ι) :
    C.eli_100 S ⊓ C.eli_100 S' = C.eli_100 fun j => C.one_le_valuation_of_integral_ratios j (S j) ⊓ C.one_le_valuation_of_integral_ratios j (S' j) := C.admissible_endomorphism_ext fun x => by
  have e : ∀ j, C.one_le_valuation_of_integral_ratios j (C.one_le_valuation_of_integral_ratios j (S j) ⊓ C.one_le_valuation_of_integral_ratios j (S' j)) = C.one_le_valuation_of_integral_ratios j (S j) ⊓ C.one_le_valuation_of_integral_ratios j (S' j) := fun j =>
    C.clamp_eq_self_of_mem (le_inf (C.low_le_submodule_value _ _) (C.low_le_submodule_value _ _)) (inf_le_left.trans (C.valuation_ratio_le _ _))
  simp only [mem_inf_iff_1, mem_combined_iff, e, forall_and]

theorem coordinate_bound_sup (S S' : Fin C.n → M.Sub ι) :
    C.eli_100 S ⊔ C.eli_100 S' = C.eli_100 fun j => C.one_le_valuation_of_integral_ratios j (S j) ⊔ C.one_le_valuation_of_integral_ratios j (S' j) := by
  have e : ∀ j, C.one_le_valuation_of_integral_ratios j (C.one_le_valuation_of_integral_ratios j (S j) ⊔ C.one_le_valuation_of_integral_ratios j (S' j)) = C.one_le_valuation_of_integral_ratios j (S j) ⊔ C.one_le_valuation_of_integral_ratios j (S' j) := fun j =>
    C.clamp_eq_self_of_mem ((C.low_le_submodule_value _ _).trans le_sup_left) (sup_le (C.valuation_ratio_le _ _) (C.valuation_ratio_le _ _))
  refine le_antisymm (sup_le (C.elimination_bound_mono fun j => (e j).symm ▸ le_sup_left)
    (C.elimination_bound_mono fun j => (e j).symm ▸ le_sup_right)) (C.le_of_eigenvalue_membership fun x hx => ?_)
  simp only [mem_combined_iff, e, mem_adjoin_inv_iff_mul_pow_mem] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.periodic_relation_of_coefficients y fun j => C.valuation_ratio_le j _ (hy j)
  refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨C.exists_multiple_of_eigenvalue_mem ι y', C.mem_combined_iff.2 fun j => hy' j ▸ hy j, C.exists_multiple_of_eigenvalue_mem ι (x - y'), C.mem_combined_iff.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem map_lift_eq_1 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.eli_100 S).map t = C.eli_100 fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.one_le_valuation_of_integral_ratios j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [one_le_valuation_of_integral_ratios, inf_eq_left.2 ((map_monomial_1 t inf_le_right).trans (map_pow_le_pow_1 t _))]
  refine le_antisymm (map_le_iff_le_comap_2.2 (C.le_of_eigenvalue_membership fun x hx => ?_)) (C.le_of_eigenvalue_membership fun x hx => ?_)
  · rw [mem_matrix_preimage_iff, ← lift_action_equivariant, mem_combined_iff]
    intro j
    have : (C.one_le_valuation_of_integral_ratios j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [one_le_valuation_of_integral_ratios, int_102.Sub.subspace_correspondence_map_sup]
      exact sup_le_sup_left (map_pow_le_pow_1 t _) _
    rw [projection_action_equivariant, e]
    exact this ⟨_, C.mem_combined_iff.1 hx j, rfl⟩
  · simp only [mem_combined_iff, e, mem_adjoin_inv_iff_mul_pow_mem, variable_pow_eq_sum_iff_map] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.periodic_relation_of_coefficients w fun j => (hw j).2
    refine ⟨C.exists_multiple_of_eigenvalue_mem ι w', C.mem_combined_iff.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.one_le_valuation_of_integral_ratios j (S j)) (hw j), ?_⟩
    rw [← lift_action_equivariant, eq_comm, image_eq_iff_sub_mem_low]
    intro j
    rw [projection_action_equivariant, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem coordinate_bound_matrix_map (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.eli_100 S).exi_108 t = C.eli_100 fun j => (C.one_le_valuation_of_integral_ratios j (S j)).exi_108 t := C.admissible_endomorphism_ext fun x => by
  rw [mem_matrix_preimage_iff, ← lift_action_equivariant, mem_combined_iff, mem_combined_iff]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.one_le_valuation_of_integral_ratios j (S j)).exi_108 t := map_le_iff_le_comap_2.1 ((map_pow_le_pow_1 t _).trans (C.low_le_submodule_value j _))
  have e : C.one_le_valuation_of_integral_ratios j ((C.one_le_valuation_of_integral_ratios j (S j)).exi_108 t) = (C.one_le_valuation_of_integral_ratios j (S j)).exi_108 t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.low_le_up j))
  rw [projection_action_equivariant, e]
  exact ⟨fun h => ⟨h, C.minor_mem_upper_submodule x j⟩, fun h => h.1⟩

theorem coordinate_sum_submodule (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.one_le_valuation_of_integral_ratios j (S.sum_index_submodule T) = (C.one_le_valuation_of_integral_ratios j S).sum_index_submodule (C.one_le_valuation_of_integral_ratios j T) := by
  simp only [one_le_valuation_of_integral_ratios, up, low, pow_sum_index, sum_index_submodule_inf, sum_index_submodule_sup]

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
    exact and_congr (C.mem_combined_iff (x := fun i => x (.inl i))).symm (C.mem_combined_iff (x := fun i => x (.inr i))).symm

theorem submodule_invariant_transform (S : M.Sub ι) : eta_100 (M := C.transfer_invariant_valuation_predicate) (C.filtration_subspace_map ι S) = eta_100 S := (C.exists_filtration_transfer ι).choose_spec.1 S
theorem filtration_map_top : C.filtration_subspace_map ι ⊤ = ⊤ := (C.exists_filtration_transfer ι).choose_spec.2.1
theorem filtration_map_bot : C.filtration_subspace_map ι ⊥ = ⊥ := by rw [submodule_value_eq_const_family]; exact C.elimination_eq_bot_of_low fun _ => bot_le
theorem transfer_preserves_diagonal_integral : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by rw [paired_integrals_eq_diagonal, ← filtration_map_top, submodule_invariant_transform, paired_integrals_eq_diagonal]

end DescendingFiltration
end Fin_101
end Ari_102
