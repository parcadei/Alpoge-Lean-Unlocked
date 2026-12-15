module
public import P.EvalSumElimEqAlgebraMapMul_M81702
public import P.Closed_M69452

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem int_102.Sub.mem_bilinear_columns_iff {M : int_102.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr mem_weighted_product_iff ?_)
  refine mem_matrix_preimage_iff.trans (mem_weighted_product_iff.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (binary_map_apply_eq_sum _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have eva_108 : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [eva_108]
  · simp
private theorem bilinear_columns_le_pow {M : int_102.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.sum_bilinear_columns_mul_transpose T ≤ U.pow (ι × κ) := fun _ hx =>
  aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (h ((mem_bilinear_columns_iff.1 hx).1 p.2)) p.1

namespace int_102.Closed_1
variable {M : int_102.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : int_102.Closed_1 𝒲)
include c
theorem smul_differential_mem_top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem pow_mem_witt_evaluation_submodule {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [int_102.Sub.weighted_pow_eq_aeval]
  exact Finset.inf_induction (c.smul_differential_mem_top ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end int_102.Closed_1

namespace Fin_101
variable {M : Fin_101.{u} R} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097)
include h c c'
theorem sup_inf_power_distrib {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_arg_9097 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_rank_ge (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := weight_sup_add_weight_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.exists_ratio_multiplier_of_finite_rank c c' (c.sup S hS S' hS') hU - m - h.exists_ratio_multiplier_of_finite_rank c c' hS hU -
    h.exists_ratio_multiplier_of_finite_rank c c' hS' hU + h.exists_ratio_multiplier_of_finite_rank c c' (c.inf S hS S' hS') hU + eta_100 U * weight_sup_add_weight_inf S S'
theorem map_inf_power (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_arg_9097 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_rank_ge (le_inf (map_monomial_1 t inf_le_left)
    ((map_monomial_1 t inf_le_right).trans (map_pow_le_pow_1 t U))) ?_).symm
  have hK : S ⊓ int_102.Sub.exi_108 t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := weight_eq_map_add_inf_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.exists_ratio_multiplier_of_finite_rank c c' (c.map t S hS) hU + e - h.exists_ratio_multiplier_of_finite_rank c c' hS hU +
    h.exists_ratio_multiplier_of_finite_rank c c' hK hU - eta_100 U * weight_eq_map_add_inf_ker t S
end Indep
theorem matrix_image_measure_eq_sub (t : Matrix κ ι R) (B : M.Sub κ) : eta_100 (M := M) (B.exi_108 t) =
    eta_100 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (eta_100 (⊤ : M.Sub ι) - eta_100 (M := M) ((⊤ : M.Sub ι).map t))
             := by
  have e1 := weight_eq_map_add_inf_ker t (B.exi_108 t)
  have e2 := weight_eq_map_add_inf_ker t (⊤ : M.Sub ι)
  rw [int_102.Sub.map_inf_preimage_eq, inf_eq_right.2 (monotone_setoid_comap t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace DescendingFiltration
variable (C : M.DescendingFiltration)

def admissible_subspaces (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.transfer_invariant_valuation_predicate.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.eli_100 S}
def invariant_subspaces (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.transfer_invariant_valuation_predicate.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.filtration_subspace_map ι S}

variable {C}
theorem odd_step_translation (c : int_102.Closed_1 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.one_le_valuation_of_integral_ratios j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.pow_mem_witt_evaluation_submodule (hC _))) _ (c.pow_mem_witt_evaluation_submodule (hC _))

theorem coordinate_family_closed (c : int_102.Closed_1 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : int_102.Closed_1 (C.admissible_subspaces 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.elimination_eq_bot_of_low fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (odd_step_translation c hC j (hS j)) _ (odd_step_translation c hC j (hS' j)), C.valuation_bound_inf S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (odd_step_translation c hC j (hS j)) _ (odd_step_translation c hC j (hS' j)), C.coordinate_bound_sup S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem_witt_evaluation_submodule (hC _))), C.map_lift_eq_1 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (odd_step_translation c hC j (hS j)), C.coordinate_bound_matrix_map t S⟩
private theorem projection_eq_sup_low {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.one_le_valuation_of_integral_ratios j Z = Z ⊔ C.low ι j := by
  rw [one_le_valuation_of_integral_ratios, inf_eq_left.2 h]
theorem column_image_sup_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.one_le_valuation_of_integral_ratios j S).sum_bilinear_columns_mul_transpose (C.one_le_valuation_of_integral_ratios j T) = (C.one_le_valuation_of_integral_ratios j S).sum_bilinear_columns_mul_transpose T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, height_bihomogeneous_le⟩ := mem_bilinear_columns_iff.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (height_bihomogeneous_le i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      mem_bilinear_columns_iff.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.low_le_submodule_value j S (aeval_mem_submodule_pow.2 fun i => aeval_mem_submodule_pow.1 (hb i) k))
  · obtain ⟨hcol, height_bihomogeneous_le⟩ := mem_bilinear_columns_iff.1 hx
    have height_linear_forms_le : x ∈ (C.up (ι × κ) j).1 := bilinear_columns_le_pow (C.valuation_ratio_le j S) hx
    exact mem_bilinear_columns_iff.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.one_le_valuation_of_integral_ratios j T)
      (Submodule.mem_inf.2 ⟨height_bihomogeneous_le i, aeval_mem_submodule_pow.2 fun k => aeval_mem_submodule_pow.1 height_linear_forms_le (i, k)⟩)⟩
  · exact mem_bilinear_columns_iff.2 ⟨fun k => C.low_le_submodule_value j S (aeval_mem_submodule_pow.2 fun i => aeval_mem_submodule_pow.1 hx (i, k)),
      fun i => C.low_le_submodule_value j T (aeval_mem_submodule_pow.2 fun k => aeval_mem_submodule_pow.1 hx (i, k))⟩
theorem column_image_inf_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.one_le_valuation_of_integral_ratios j S).sum_bilinear_columns_mul_transpose T ⊓ C.low (ι × κ) j = (C.low ι j).sum_bilinear_columns_mul_transpose T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (bilinear_columns_le_pow le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact mem_bilinear_columns_iff.2 ⟨fun k => aeval_mem_submodule_pow.2 fun i => aeval_mem_submodule_pow.1 hl (i, k), (mem_bilinear_columns_iff.1 hx).2⟩
  · obtain ⟨hcol, height_bihomogeneous_le⟩ := mem_bilinear_columns_iff.1 hx
    exact mem_bilinear_columns_iff.2 ⟨fun k => C.low_le_submodule_value j S (hcol k), height_bihomogeneous_le⟩
theorem column_image_family_bound (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.eli_100 S).sum_bilinear_columns_mul_transpose (C.filtration_subspace_map κ T) = C.eli_100 fun j => (C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose T := by
  have key : ∀ j, C.one_le_valuation_of_integral_ratios j ((C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose T) = (C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose (C.one_le_valuation_of_integral_ratios j T) := fun j
      => by
    rw [projection_eq_sup_low (bilinear_columns_le_pow (C.valuation_ratio_le j _)), column_image_sup_low]
  refine C.admissible_endomorphism_ext fun x => ?_
  rw [mem_combined_iff, mem_bilinear_columns_iff, submodule_value_eq_const_family]
  simp only [key, mem_bilinear_columns_iff]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.mem_combined_iff (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.mem_combined_iff (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.mem_combined_iff (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.mem_combined_iff (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem valuation_families_indep : C.transfer_invariant_valuation_predicate.Indep (C.admissible_subspaces 𝒲) (C.invariant_subspaces h_arg_9097) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [column_image_family_bound, matrix_subspace_rank_bound, matrix_subspace_rank_bound, C.submodule_invariant_transform, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := weight_sup_add_weight_inf ((C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose T) (C.low (ι × κ) j)
  rw [column_image_inf_low, h _ (odd_step_translation c hC j (hS j)) _ hT, h _ (c.pow_mem_witt_evaluation_submodule (hC _)) _ hT] at m
  rw [projection_eq_sup_low (bilinear_columns_le_pow (C.valuation_ratio_le j _)), sub_mul]
  linarith
include c'
theorem filtration_subspace_map_sup {S S' : M.Sub ι} (hS : S ∈ h_arg_9097 ι) (hS' : S' ∈ h_arg_9097 ι) :
    C.filtration_subspace_map ι (S ⊔ S') = C.filtration_subspace_map ι S ⊔ C.filtration_subspace_map ι S' := by
  rw [submodule_value_eq_const_family, submodule_value_eq_const_family, submodule_value_eq_const_family, coordinate_bound_sup]
  refine C.elimination_bound_congr fun j => ?_
  rw [C.clamp_eq_self_of_mem (le_sup_of_le_left (C.low_le_submodule_value j S)) (sup_le (C.valuation_ratio_le j S)
      (C.valuation_ratio_le j S')),
    one_le_valuation_of_integral_ratios, one_le_valuation_of_integral_ratios, one_le_valuation_of_integral_ratios, Indep.sup_inf_power_distrib h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem filtration_subspace_map_inf_1 {S S' : M.Sub ι} (hS : S ∈ h_arg_9097 ι) (hS' : S' ∈ h_arg_9097 ι) :
    C.filtration_subspace_map ι (S ⊓ S') = C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι S' := by
  refine eq_of_le_of_rank_ge ((C.filtration_subspace_map ι).monotone.map_inf_le S S') ?_
  have m1 := weight_sup_add_weight_inf (C.filtration_subspace_map ι S) (C.filtration_subspace_map ι S')
  rw [← filtration_subspace_map_sup h c c' hC hS hS', C.submodule_invariant_transform, C.submodule_invariant_transform, C.submodule_invariant_transform] at m1
  rw [C.submodule_invariant_transform]
  linarith [weight_sup_add_weight_inf S S']
theorem filtration_subspace_map_natural (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h_arg_9097 ι) :
    C.filtration_subspace_map κ (S.map t) = (C.filtration_subspace_map ι S).map t := by
  rw [submodule_value_eq_const_family, submodule_value_eq_const_family, map_lift_eq_1]
  refine C.elimination_bound_congr fun j => ?_
  rw [one_le_valuation_of_integral_ratios, one_le_valuation_of_integral_ratios, ← Indep.map_inf_power h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem filtration_map_commutes_with_matrix (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h_arg_9097 κ) :
    C.filtration_subspace_map ι (S.exi_108 t) = (C.filtration_subspace_map κ S).exi_108 t := by
  refine eq_of_le_of_rank_ge (C.filtration_matrix_map_le t S) ?_
  have e2 : (⊤ : C.transfer_invariant_valuation_predicate.Sub ι).map t = C.filtration_subspace_map κ ((⊤ : M.Sub ι).map t) := by
    rw [filtration_subspace_map_natural h c c' hC t (c'.smul_differential_mem_top ι), C.filtration_map_top]
  have e1 : (⊤ : C.transfer_invariant_valuation_predicate.Sub ι).map t ⊓ C.filtration_subspace_map κ S = C.filtration_subspace_map κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, filtration_subspace_map_inf_1 h c c' hC (c'.map t ⊤ (c'.smul_differential_mem_top ι)) hS]
  have a1 := matrix_image_measure_eq_sub (M := C.transfer_invariant_valuation_predicate) t (C.filtration_subspace_map κ S)
  rw [e1, C.submodule_invariant_transform, e2, C.submodule_invariant_transform, ← C.filtration_map_top, C.submodule_invariant_transform] at a1
  rw [C.submodule_invariant_transform]
  linarith [matrix_image_measure_eq_sub t S]
theorem auxiliary_family_closed : int_102.Closed_1 (C.invariant_subspaces h_arg_9097) where
  bot ι _ := ⟨⊥, c'.bot ι, C.filtration_map_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (filtration_subspace_map_inf_1 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (filtration_subspace_map_sup h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (filtration_subspace_map_natural h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (filtration_map_commutes_with_matrix h c c' hC t hS).symm⟩
theorem inf_transfer_le_transfer_inf (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ h_arg_9097 Unit) :
    C.one_le_valuation_of_integral_ratios j U ⊓ C.one_le_valuation_of_integral_ratios j V ≤ C.one_le_valuation_of_integral_ratios j (U ⊓ V) := by
  have e := Indep.sup_inf_power_distrib h c c' (c.inf _ hU _ (c.pow_mem_witt_evaluation_submodule (hC j.castSucc))) (c.pow_mem_witt_evaluation_submodule (hC
      j.succ)) hV
  rw [int_102.Sub.pow_unit_1 V] at e
  calc C.one_le_valuation_of_integral_ratios j U ⊓ C.one_le_valuation_of_integral_ratios j V ≤ C.one_le_valuation_of_integral_ratios j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.one_le_valuation_of_integral_ratios j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.low_le_submodule_value j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.one_le_valuation_of_integral_ratios j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.low_le_submodule_value j _))) (C.low_le_submodule_value j _)
end DescendingFiltration
end Fin_101
end Ari_102
