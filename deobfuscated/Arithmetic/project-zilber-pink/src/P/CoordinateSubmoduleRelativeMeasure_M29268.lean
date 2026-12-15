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

theorem distance_axioms_smul (M : RelativeSubmoduleMeasure.{u} R) (c : ℝ≥0) :
    SubobjectDistanceAxioms M.toint_102 fun A B => c * M.rel A B where
  ree_100 h := by rw [M.ree_100 h, mul_zero]
  rel_inf_right A B := by rw [M.rel_inf_right]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem sup_ne_top_of_scaled_sup_ne_top {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem strict_measure_scaled (M : Fin_101.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family M.toint_102 (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (sup_ne_top_of_scaled_sup_ne_top hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (sup_ne_top_of_scaled_sup_ne_top hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section IteratedIdealBounds
variable {κ : Type} [Fintype κ]

theorem distance_axioms_product_index (M : RelativeSubmoduleMeasure.{u} R) (A B : M.toint_102.Sub κ) (hBA : B ≤ A) :
    SubobjectDistanceAxioms (int_102.sq_le_sum_norm_pow_sq A B hBA) fun S T => M.rel (product_index_submodule S) (product_index_submodule T) where
  ree_100 h := M.ree_100 (subobject_map_le_iff.mpr h)
  rel_inf_right S T := by rw [product_index_inf, M.rel_inf_right]
  rel_add h₁ h₂ := M.rel_add (subobject_map_le_iff.mpr h₁) (subobject_map_le_iff.mpr h₂)
  rel_map t S T := by
    rw [product_index_sup, product_index_map, sup_assoc, sup_eq_right.mpr (rank_minor_le_product_submodule T), M.rel_map,
      product_index_preimage, ← M.rel_inf_right _ (_ ⊓ A.exists_complementary_rank_minor _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (product_submodule_le_complement S), M.rel_inf_right]

theorem quotient_lift_compatibility (M : CompleteStrictRank.{u} R) (A B : M.toint_102.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.sq_le_sum_norm_pow_sq A B hBA) (fun S T => M.rel (product_index_submodule S) (product_index_submodule T)) h') where
  strict hST := subobject_map_le_iff.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => product_index_submodule (S n)) (fun m n hmn => subobject_map_le_iff.mpr (hS hmn)) hs
      have hle n : product_index_submodule (S n) ≤ X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (product_submodule_le_complement _))
      have hX : X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι ≤ X :=
        sup_le inf_le_left ((rank_minor_le_product_submodule (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨induced_submodule_of_product hBA X, fun n => ?_, ?_⟩ <;> simp only [complementary_projection_eq_inf_sup]
      · exact M.ree_100 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => product_index_submodule (S n)) (fun m n hmn => subobject_map_le_iff.mpr (hS hmn)) hs
      have hle n : X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι ≤ product_index_submodule (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (rank_minor_le_product_submodule _)
      have hX : X ≤ X ⊓ A.exists_complementary_rank_minor ι ⊔ B.exists_complementary_rank_minor ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (product_submodule_le_complement _)))
      refine ⟨induced_submodule_of_product hBA X, fun n => ?_, ?_⟩ <;> simp only [complementary_projection_eq_inf_sup]
      · exact M.ree_100 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.toint_102.Sub κ) : exists_polynomial_lift_with_support (Equiv.punitProd κ).symm C = C.exists_complementary_rank_minor Unit := by
      ext x
      rw [mem_reindex_submodule_iff, Sub.mem_swapped_product_iff]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [subspace_minor_left, subspace_minor_right, ← e, relative_measure_reindex]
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

theorem coordinate_submodule_inf (A B : (int_102.wei_100 N).Sub ι) (j : J) :
    weighted_product_component (A ⊓ B) j = weighted_product_component A j ⊓ weighted_product_component B j :=
  congrFun ((coordinate_submodule_map_1 N ι).symm.map_inf A B) j

theorem coordinate_submodule_sup (A B : (int_102.wei_100 N).Sub ι) (j : J) :
    weighted_product_component (A ⊔ B) j = weighted_product_component A j ⊔ weighted_product_component B j :=
  congrFun ((coordinate_submodule_map_1 N ι).symm.map_sup A B) j

theorem coordinate_submodule_map (t : Matrix κ ι R) (A : (int_102.wei_100 N).Sub ι) (j : J) :
    weighted_product_component (A.map t) j = (weighted_product_component A j).map t := by
  rw [← recover_submodule A, ← product_subobject_commutes_with_map, components_of_assembled_submodule, components_of_assembled_submodule]

theorem coordinate_submodule_matrix_preimage (t : Matrix κ ι R) (A : (int_102.wei_100 N).Sub κ) (j : J) :
    weighted_product_component (A.exi_108 t) j = (weighted_product_component A j).exi_108 t := by
  rw [← recover_submodule A, ← product_subobject_matrix_map, components_of_assembled_submodule, components_of_assembled_submodule]
end Comp

variable [Fintype J]
theorem coordinate_submodule_relative_measure (M : J → Fin_101.{u} R) : SubobjectDistanceAxioms (int_102.wei_100 fun j => (M j).toint_102)
    fun A B => ∑ j, (M j).rel (weighted_product_component A j) (weighted_product_component B j) where
  ree_100 h := Finset.sum_eq_zero fun j _ => (M j).ree_100 (coordinate_submodule_monotone h j)
  rel_inf_right A B := Finset.sum_congr rfl fun j _ => by rw [coordinate_submodule_inf, (M j).rel_inf_right]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (coordinate_submodule_monotone h₁ j) (coordinate_submodule_monotone h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [coordinate_submodule_sup, coordinate_submodule_map, coordinate_submodule_matrix_preimage, (M j).rel_map]

private theorem sup_ne_top_of_sum_sup_ne_top {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem coordinate_submodule_quotient_compatibility (M : J → Fin_101.{u} R) (h) : StrictCompleteRelativeMeasure (RelativeSubmoduleMeasure.reindex_bounded_family (int_102.wei_100 fun j => (M j).toint_102)
    (fun A B => ∑ j, (M j).rel (weighted_product_component A j) (weighted_product_component B j)) h) where
  strict hAB := (coordinate_submodule_map_1 _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => weighted_product_component (A n) j)
        (fun m n hmn => coordinate_submodule_monotone (hA hmn) j) (sup_ne_top_of_sum_sup_ne_top hs j)
      refine ⟨product_subobject_1 X, fun n => ?_, ?_⟩ <;> simp only [components_of_assembled_submodule]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => weighted_product_component (A n) j)
        (fun m n hmn => coordinate_submodule_monotone (hA hmn) j) (sup_ne_top_of_sum_sup_ne_top hs j)
      refine ⟨product_subobject_1 X, fun n => ?_, ?_⟩ <;> simp only [components_of_assembled_submodule]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← product_subobject_top_1, ← product_subobject_bot_1, components_of_assembled_submodule]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end Ari_102.FiniteMatrices_1
