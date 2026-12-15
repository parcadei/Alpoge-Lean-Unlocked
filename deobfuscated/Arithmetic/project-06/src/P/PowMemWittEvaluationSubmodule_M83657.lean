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
  refine and_congr mem_weighted_product_iff (mem_matrix_preimage_iff.trans ?_)
  rw [matrix_action_eq_reindex Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_weighted_product_iff

namespace int_102.Closed_1
variable {M : int_102.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : int_102.Closed_1 𝒲)
include c
theorem smul_differential_mem_top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem pow_mem_witt_evaluation_submodule {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [weighted_pow_eq_aeval]
  exact Finset.inf_induction (c.smul_differential_mem_top ι) c.inf fun _ _ => c.comap _ _ h
end int_102.Closed_1

namespace Fin_101
variable {M : Fin_101.{u} R} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097)
include h c c'
theorem sup_inf_power_distrib {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_arg_9097 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_rank_ge (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := weight_sup_add_weight_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.exists_ratio_multiplier_of_finite_rank c c' hS hU, h.exists_ratio_multiplier_of_finite_rank c c' hS' hU,
    h.exists_ratio_multiplier_of_finite_rank c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.exists_ratio_multiplier_of_finite_rank c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (weight_sup_add_weight_inf S S')]
  exact le_of_eq (by ring)
theorem map_inf_power (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_arg_9097 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_rank_ge (le_inf (map_monomial_1 t inf_le_left) ((map_monomial_1 t inf_le_right).trans (map_pow_le_pow_1 t U)))
    ?_).symm
  have h₁ := weight_eq_map_add_inf_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.exists_ratio_multiplier_of_finite_rank c c' hS hU,
    h.exists_ratio_multiplier_of_finite_rank c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, weight_eq_map_add_inf_ker t S] at h₁
  rw [h.exists_ratio_multiplier_of_finite_rank c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem matrix_image_measure_eq_sub (t : Matrix κ ι R) (B : M.Sub κ) : eta_100 (M := M) (B.exi_108 t) =
    eta_100 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (eta_100 (⊤ : M.Sub ι) - eta_100 (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [weight_eq_map_add_inf_ker t (B.exi_108 t), map_inf_preimage_eq, inf_eq_right.2 (monotone_setoid_comap t bot_le), weight_eq_map_add_inf_ker t ⊤, top_inf_eq]
  ring

namespace DescendingFiltration
variable (C : M.DescendingFiltration)

def admissible_subspaces (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.transfer_invariant_valuation_predicate.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.eli_100 S}
def invariant_subspaces (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.transfer_invariant_valuation_predicate.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.filtration_subspace_map ι S}

variable {C}
theorem odd_step_translation (c : int_102.Closed_1 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.one_le_valuation_of_integral_ratios j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.pow_mem_witt_evaluation_submodule (hC _))) _ (c.pow_mem_witt_evaluation_submodule (hC _))

theorem coordinate_family_closed (c : int_102.Closed_1 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : int_102.Closed_1 (C.admissible_subspaces 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.elimination_eq_bot_of_low fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (odd_step_translation c hC j (hS j)) _ (odd_step_translation c hC j (hS' j)), C.valuation_bound_inf S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (odd_step_translation c hC j (hS j)) _ (odd_step_translation c hC j (hS' j)), C.coordinate_bound_sup S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem_witt_evaluation_submodule (hC _))), C.map_lift_eq_1 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (odd_step_translation c hC j (hS j)), C.coordinate_bound_matrix_map t S⟩

theorem column_image_sup_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.one_le_valuation_of_integral_ratios j S).sum_bilinear_columns_mul_transpose (C.one_le_valuation_of_integral_ratios j T) = (C.one_le_valuation_of_integral_ratios j S).sum_bilinear_columns_mul_transpose T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := mem_bilinear_columns_iff.1 hx
    choose y hy z hz e using fun i => mem_adjoin_inv_iff_mul_pow_mem.1 (h₂ i)
    refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨fun p => y p.1 p.2, mem_bilinear_columns_iff.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.low_le_submodule_value j S (aeval_mem_submodule_pow.2 fun i => aeval_mem_submodule_pow.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := mem_bilinear_columns_iff.1 hx
    exact mem_bilinear_columns_iff.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.one_le_valuation_of_integral_ratios j T)
      ⟨h₂ i, aeval_mem_submodule_pow.2 fun k => aeval_mem_submodule_pow.1 (C.valuation_ratio_le j S (h₁ k)) i⟩⟩
  · exact mem_bilinear_columns_iff.2 ⟨fun k => C.low_le_submodule_value j S (aeval_mem_submodule_pow.2 fun i => aeval_mem_submodule_pow.1 hx (i, k)),
      fun i => C.low_le_submodule_value j T (aeval_mem_submodule_pow.2 fun k => aeval_mem_submodule_pow.1 hx (i, k))⟩

theorem column_image_inf_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.one_le_valuation_of_integral_ratios j S).sum_bilinear_columns_mul_transpose T ⊓ C.low (ι × κ) j = (C.low ι j).sum_bilinear_columns_mul_transpose T := ext_apply_of_mem fun x => by
  simp only [mem_inf_iff_1, mem_bilinear_columns_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => aeval_mem_submodule_pow.2 fun i => aeval_mem_submodule_pow.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.low_le_submodule_value j S (h₁ k), h₂⟩, aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (h₁ p.2) p.1⟩⟩

theorem column_image_family_bound (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.eli_100 S).sum_bilinear_columns_mul_transpose (C.filtration_subspace_map κ T) = C.eli_100 fun j => (C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose T := C.admissible_endomorphism_ext fun x => by
  have e : ∀ j, C.one_le_valuation_of_integral_ratios j ((C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose T) = (C.one_le_valuation_of_integral_ratios j (S j)).sum_bilinear_columns_mul_transpose (C.one_le_valuation_of_integral_ratios j T) := fun j => by
    rw [column_image_sup_low, one_le_valuation_of_integral_ratios, inf_eq_left.2]
    exact fun y hy => aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (C.valuation_ratio_le j _ ((mem_bilinear_columns_iff.1 hy).1 p.2)) p.1
  rw [submodule_value_eq_const_family, mem_bilinear_columns_iff, mem_combined_iff]
  simp only [e, mem_bilinear_columns_iff, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.mem_combined_iff (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.mem_combined_iff (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem valuation_families_indep : C.transfer_invariant_valuation_predicate.Indep (C.admissible_subspaces 𝒲) (C.invariant_subspaces h_arg_9097) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [column_image_family_bound, matrix_subspace_rank_bound, matrix_subspace_rank_bound, submodule_invariant_transform, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell_bound_eq_measure_real, column_image_inf_low, inf_eq_left.2, h _ (odd_step_translation c hC j (hS j)) _ hT, h _ (c.pow_mem_witt_evaluation_submodule (hC _)) _ hT,
    sub_mul]
  exact fun y hy => aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (C.valuation_ratio_le j _ ((mem_bilinear_columns_iff.1 hy).1 p.2)) p.1

include c'
theorem filtration_subspace_map_sup {S S' : M.Sub ι} (hS : S ∈ h_arg_9097 ι) (hS' : S' ∈ h_arg_9097 ι) :
    C.filtration_subspace_map ι (S ⊔ S') = C.filtration_subspace_map ι S ⊔ C.filtration_subspace_map ι S' := by
  rw [submodule_value_eq_const_family, submodule_value_eq_const_family, submodule_value_eq_const_family, coordinate_bound_sup, ← elimination_bound_transform]
  congr 1
  funext j
  rw [one_le_valuation_of_integral_ratios, one_le_valuation_of_integral_ratios, one_le_valuation_of_integral_ratios, Indep.sup_inf_power_distrib h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem filtration_subspace_map_inf_1 {S S' : M.Sub ι} (hS : S ∈ h_arg_9097 ι) (hS' : S' ∈ h_arg_9097 ι) :
    C.filtration_subspace_map ι (S ⊓ S') = C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι S' := by
  refine eq_of_le_of_rank_ge ((C.filtration_subspace_map ι).monotone.map_inf_le S S') ?_
  have h₁ := weight_sup_add_weight_inf (C.filtration_subspace_map ι S) (C.filtration_subspace_map ι S')
  rw [← filtration_subspace_map_sup h c c' hC hS hS', submodule_invariant_transform, submodule_invariant_transform, submodule_invariant_transform, ← weight_sup_add_weight_inf S S'] at h₁
  rw [submodule_invariant_transform]
  linarith
theorem filtration_subspace_map_natural (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h_arg_9097 ι) :
    C.filtration_subspace_map κ (S.map t) = (C.filtration_subspace_map ι S).map t := by
  rw [submodule_value_eq_const_family, submodule_value_eq_const_family, map_lift_eq_1]
  refine C.elimination_bound_congr fun j => ?_
  rw [← Indep.map_inf_power h.symm c' c t hS (hC _), one_le_valuation_of_integral_ratios, one_le_valuation_of_integral_ratios, inf_assoc, inf_idem]
theorem filtration_map_commutes_with_matrix (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h_arg_9097 κ) :
    C.filtration_subspace_map ι (S.exi_108 t) = (C.filtration_subspace_map κ S).exi_108 t := by
  refine eq_of_le_of_rank_ge (C.measure_preserving_transfer_1.le_comap t S) ?_
  rw [matrix_image_measure_eq_sub, submodule_invariant_transform, matrix_image_measure_eq_sub, ← filtration_map_top, ← filtration_subspace_map_natural h c c' hC t (c'.smul_differential_mem_top ι),
    ← filtration_subspace_map_inf_1 h c c' hC (c'.map t _ (c'.smul_differential_mem_top ι)) hS, submodule_invariant_transform, submodule_invariant_transform, submodule_invariant_transform]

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
  have h₁ : C.one_le_valuation_of_integral_ratios j U ⊓ C.one_le_valuation_of_integral_ratios j V ≤ C.one_le_valuation_of_integral_ratios j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.one_le_valuation_of_integral_ratios j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.low_le_submodule_value j U)]
  have h₂ := h.sup_inf_power_distrib c c' (c.inf _ hU _ (c.pow_mem_witt_evaluation_submodule (ι := Unit) (hC j.castSucc)))
    (c.pow_mem_witt_evaluation_submodule (ι := Unit) (hC j.succ)) hV
  rw [pow_unit_1 V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [one_le_valuation_of_integral_ratios, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end DescendingFiltration
end Fin_101
end Ari_102
