module

public import P.EvalSumElimEqAlgebraMapMul_M31633

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrices_1
universe u
open int_102 int_102.Sub
variable {R : Type} [CommRing R]

theorem distance_axioms_smul (M : RelativeSubmoduleMeasure.{u} R) (c : ℝ≥0) : SubobjectDistanceAxioms M.toint_102 fun A B => c * M.rel A B where
  ree_100 h := by rw [M.ree_100 h, mul_zero]
  rel_inf_right A B := by rw [M.rel_inf_right]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem sup_ne_top_of_scaled_sup_ne_top {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_const_mul_zero (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem strict_measure_scaled (M : Fin_101.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family M.toint_102 (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (sup_ne_top_of_scaled_sup_ne_top hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_const_mul_zero c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (sup_ne_top_of_scaled_sup_ne_top hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_const_mul_zero c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section IteratedIdealBounds
variable {κ : Type} [Fintype κ]

theorem distance_axioms_product_index (M : RelativeSubmoduleMeasure.{u} R) (A B : M.toint_102.Sub κ) (hBA : B ≤ A) :
    SubobjectDistanceAxioms (int_102.sq_le_sum_norm_pow_sq A B hBA) fun S T => M.rel (product_index_submodule S) (product_index_submodule T) where
  ree_100 h := M.ree_100 (subobject_map_le_iff.2 h)
  rel_inf_right S T := by rw [product_index_inf, M.rel_inf_right]
  rel_add h h' := M.rel_add (subobject_map_le_iff.2 h) (subobject_map_le_iff.2 h')
  rel_map t S T := by
    rw [product_index_sup, product_index_map, product_index_preimage, sup_assoc, sup_eq_right.2 (rank_minor_le_product_submodule T), M.rel_map]
    refine M.rel_eq_of_inf_eq ?_
    rw [inf_comm (Sub.exi_108 _ _), ← inf_assoc, inf_eq_left.2 (product_submodule_le_complement S)]

theorem quotient_lift_compatibility (M : CompleteStrictRank.{u} R) (A B : M.toint_102.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.sq_le_sum_norm_pow_sq A B hBA) (fun S T => M.rel (product_index_submodule S) (product_index_submodule T)) h') where
  strict e := subobject_map_le_iff.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => product_index_submodule (S n)) (fun _ _ l => subobject_map_le_iff.2 (hS l)) hb
        have low : B.exists_complementary_rank_minor _ ≤ X := (rank_minor_le_product_submodule (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.exists_complementary_rank_minor _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_antitone_right_1 X (product_submodule_le_complement (S n))
        refine ⟨induced_submodule_of_product hBA X, ?_⟩
        change (∀ n, M.rel _ (product_index_submodule _) = 0) ∧ Tendsto (fun n => M.rel (product_index_submodule _) _) _ _
        rw [product_index_induced_eq_self low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => product_index_submodule (S n)) (fun _ _ l => subobject_map_le_iff.2 (hS l)) hb
        have high : X ≤ A.exists_complementary_rank_minor _ := (M.strict (h₀ 0)).trans (product_submodule_le_complement (S 0))
        have low : B.exists_complementary_rank_minor _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_monotone_left (rank_minor_le_product_submodule (S n)) X
        refine ⟨induced_submodule_of_product hBA X, ?_⟩
        change (∀ n, M.rel (product_index_submodule _) _ = 0) ∧ Tendsto (fun n => M.rel _ (product_index_submodule _)) _ _
        rw [product_index_induced_eq_self low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (product_index_submodule _) (product_index_submodule _) ≠ ∞
    rw [subspace_minor_left, subspace_minor_right, M.relation_replicate_eq_card_mul]
    simpa using h
end IteratedIdealBounds

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → int_102.{u} R}
def coordinate_submodule_map_1 (N : J → int_102.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (int_102.wei_100 N).Sub ι where
  toFun := product_subobject_1
  invFun := weighted_product_component
  left_inv := components_of_assembled_submodule
  right_inv := recover_submodule
  map_rel_iff' := product_subobject_le_iff
theorem coordinate_submodule_monotone {A B : (int_102.wei_100 N).Sub ι} (h : A ≤ B) (j : J) : weighted_product_component A j ≤ weighted_product_component B j :=
  (coordinate_submodule_map_1 N ι).symm.monotone h j
theorem coordinate_submodule_inf (A B : (int_102.wei_100 N).Sub ι) (j : J) : weighted_product_component (A ⊓ B) j = weighted_product_component A j ⊓ weighted_product_component B j :=
  congrFun ((coordinate_submodule_map_1 N ι).symm.map_inf A B) j
theorem coordinate_submodule_sup (A B : (int_102.wei_100 N).Sub ι) (j : J) : weighted_product_component (A ⊔ B) j = weighted_product_component A j ⊔ weighted_product_component B j :=
  congrFun ((coordinate_submodule_map_1 N ι).symm.map_sup A B) j
theorem coordinate_submodule_map (t : Matrix κ ι R) (A : (int_102.wei_100 N).Sub ι) (j : J) : weighted_product_component (A.map t) j = (weighted_product_component A j).map t := by
  conv_lhs => rw [← recover_submodule A, ← product_subobject_commutes_with_map, components_of_assembled_submodule]
theorem coordinate_submodule_matrix_preimage (t : Matrix κ ι R) (A : (int_102.wei_100 N).Sub κ) (j : J) :
    weighted_product_component (A.exi_108 t) j = (weighted_product_component A j).exi_108 t := by
  conv_lhs => rw [← recover_submodule A, ← product_subobject_matrix_map, components_of_assembled_submodule]
end Comp

variable [Fintype J]
theorem coordinate_submodule_relative_measure (M : J → Fin_101.{u} R) : SubobjectDistanceAxioms (int_102.wei_100 fun j => (M j).toint_102)
    fun A B => ∑ j, (M j).rel (weighted_product_component A j) (weighted_product_component B j) where
  ree_100 h := Finset.sum_eq_zero fun j _ => (M j).ree_100 (coordinate_submodule_monotone h j)
  rel_inf_right A B := by simp only [coordinate_submodule_inf, RelativeSubmoduleMeasure.rel_inf_right]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (coordinate_submodule_monotone h j) (coordinate_submodule_monotone h' j)
  rel_map t A B := by simp only [coordinate_submodule_sup, coordinate_submodule_map, coordinate_submodule_matrix_preimage, RelativeSubmoduleMeasure.rel_map]

private theorem sup_ne_top_of_sum_sup_ne_top {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_finset_sum_zero {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem coordinate_submodule_quotient_compatibility (M : J → Fin_101.{u} R) (h) : StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.wei_100 fun j => (M j).toint_102)
    (fun A B => ∑ j, (M j).rel (weighted_product_component A j) (weighted_product_component B j)) h) where
  strict {_ _ A B} e := (coordinate_submodule_map_1 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => weighted_product_component (A n) j)
          (fun _ _ l => coordinate_submodule_monotone (hA l) j) (sup_ne_top_of_sum_sup_ne_top hb j)
        refine ⟨product_subobject_1 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [components_of_assembled_submodule, h₀]
        · exact tendsto_finset_sum_zero fun j => by simpa only [components_of_assembled_submodule] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => weighted_product_component (A n) j)
          (fun _ _ l => coordinate_submodule_monotone (hA l) j) (sup_ne_top_of_sum_sup_ne_top hb j)
        refine ⟨product_subobject_1 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [components_of_assembled_submodule, h₀]
        · exact tendsto_finset_sum_zero fun j => by simpa only [components_of_assembled_submodule] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _

end Pi

end Ari_102.FiniteMatrices_1
