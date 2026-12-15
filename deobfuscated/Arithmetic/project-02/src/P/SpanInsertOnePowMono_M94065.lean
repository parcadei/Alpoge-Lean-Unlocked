module

public import P.ConfigurationConditionTransform_M24852
public import P.FlatConditionTranspose_M10269
public import P.Core_M38654

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration_1
open int_102 int_102.Sub

section exists_independent_test_columns
variable {M : int_102.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem gradient_estimate_mono (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : homogeneous_gradient_estimate v U ≤ homogeneous_gradient_estimate v U' := map_monomial_1 _ h

theorem gradient_preserves_join (v : σ → ℚ) (U U' : M.Sub Unit) : homogeneous_gradient_estimate v (U ⊔ U') = homogeneous_gradient_estimate v U ⊔ homogeneous_gradient_estimate v U' := Sub.subspace_correspondence_map_sup _ _ _

theorem gradient_le_pow (v : σ → ℚ) (U : M.Sub Unit) : homogeneous_gradient_estimate v U ≤ pow σ U := by
  simpa only [pow_unit_1, homogeneous_gradient_estimate] using map_pow_le_pow_1 (Matrix.of fun i (_ : Unit) => v i) U

theorem gradient_zero_eq_bot (U : M.Sub Unit) : homogeneous_gradient_estimate (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (map_le_iff_le_comap_1.2 (le_top.trans (matrix_preimage_zero _).ge))

theorem span_insert_one_pow_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.aeval_mem_submodule_pow.2 fun i => h (Sub.aeval_mem_submodule_pow.1 hx i)

theorem column_image_le_matrix_image (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ exists_independent_test_columns q U :=
  le_sup (f := fun i => homogeneous_gradient_estimate (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_span_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : exists_independent_test_columns q U ≤ exists_independent_test_columns q U' :=
  sup_mono_fun fun i _ => gradient_estimate_mono _ (h i)

theorem test_columns_le_pow (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    exists_independent_test_columns q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (gradient_estimate_mono _ (h i)).trans (gradient_le_pow _ _)

theorem gradient_sup_le (v : σ → ℚ) (U K : M.Sub Unit) : homogeneous_gradient_estimate v (U ⊔ K) ≤ homogeneous_gradient_estimate v U ⊔ pow σ K := by
  rw [gradient_preserves_join]
  exact sup_le_sup_left (gradient_le_pow _ _) _

theorem matrix_span_sup_congr {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, homogeneous_gradient_estimate (fun m => q m i) (U i) ⊔ T = homogeneous_gradient_estimate (fun m => q' m i) (U' i) ⊔ T) : exists_independent_test_columns q U ⊔ T = exists_independent_test_columns q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (column_image_le_matrix_image q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (column_image_le_matrix_image q U i) T))

theorem test_columns_append_eq_sup (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    exists_independent_test_columns (Matrix.fromCols q q') (Sum.elim U U') = exists_independent_test_columns q U ⊔ exists_independent_test_columns q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (column_image_le_matrix_image q U _), le_sup_of_le_right (column_image_le_matrix_image q' U' _)]
  · exact column_image_le_matrix_image (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact column_image_le_matrix_image (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem identity_minor_eq_power (K : M.Sub Unit) : exists_complementary_rank_minor (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine ext_apply_of_mem fun x => ?_
  rw [exists_complementary_rank_minor, mem_finset_inf_iff, Sub.aeval_mem_submodule_pow]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← matrix_action_eq_reindex (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact mem_matrix_preimage_iff

theorem identity_matrix_constructions_eq (U : M.Sub Unit) : exists_independent_test_columns (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (test_columns_le_pow _ fun _ => le_rfl) ?_
  rw [← identity_minor_eq_power]
  refine inf_matrix_bounds_le _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => column_image_le_matrix_image 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem sup_pow_eq_sup (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (span_insert_one_pow_mono le_sup_left) (span_insert_one_pow_mono le_sup_right))
  rw [← identity_matrix_constructions_eq, ← identity_matrix_constructions_eq U]
  exact Finset.sup_le fun j _ => (gradient_sup_le _ _ _).trans (sup_le_sup_right (column_image_le_matrix_image 1 (fun _ => U) j) _)
end exists_independent_test_columns

section rel
variable (M : RelativeSubmoduleMeasure.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem relative_join_le_add (A B C : M.toint_102.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.rel_triangle_1 _ (C ⊔ B) _).trans (add_le_add (M.rel_finset_sup_le_integral _ _ _) (M.rel_sup_left _ _).le)

theorem rel_sup_le_sum {J : Type} (s : Finset J) (A : J → M.toint_102.Sub σ) (C : M.toint_102.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.ree_100]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (relative_join_le_add M _ _ _).trans (add_le_add le_rfl ih)

theorem test_column_distance_le_sum (q : Matrix σ ι ℚ) (U X : ι → M.toint_102.Sub Unit) {T : M.toint_102.Sub σ}
    (h : ∀ i, homogeneous_gradient_estimate (fun m => q m i) (X i) ≤ T) : M.rel (exists_independent_test_columns q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_sup_le_sum M _ _ _).trans
    (sum_le_sum fun i _ => (M.rel_antitone_right_1 _ (h i)).trans (M.rel_map_le _ _ _))
end rel

section weight_sequence_bounds
variable {M : CompleteStrictRank.{0} ℚ} {A B : M.toint_102.Sub Unit} (W : SubobjectIntervalQuotient M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem map_sup_homogeneous (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toint_102.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => homogeneous_gradient_estimate (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => homogeneous_gradient_estimate (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ pow σ A := fun i => (gradient_estimate_mono _ (hA i)).trans (gradient_le_pow _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.read_pow_eq_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.subobject_pair_condition _ _ _ le_sup_right (sup_le (up j) (span_insert_one_pow_mono hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (span_insert_one_pow_mono hBA)), ih]
    exact congrArg (· ⊔ _) (W.matrix_image_condition _ _ (by rw [pow_unit_1]; exact hB j) (by rw [pow_unit_1]; exact hA j))

theorem test_column_relative_measure_eq (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toint_102.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : Fin_101.eta_100 (matrix_subspace v fun i => W.read Unit (U i)) =
      (M.rel (exists_independent_test_columns (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.rel_read_eq _ _ _ le_sup_right (sup_le (test_columns_le_pow _ hA) (span_insert_one_pow_mono hBA)) le_rfl (span_insert_one_pow_mono hBA), exists_independent_test_columns,
    map_sup_homogeneous W hBA _ hB hA, W.read_pow_eq_bot, matrix_subspace, ← Finset.sup_univ_eq_iSup]
  rfl
end weight_sequence_bounds

section place_interpolation_coeff
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FilteredMatrixGauge C R} {ρ : MonotoneSubspacePair r} {ρ' : MonotoneSubspacePair r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_const_unit (ρ : MonotoneSubspacePair r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [MonotoneSubspacePair.low]

theorem subspace_correspondence_power (k : R) : MonotoneSubspacePair.SubspaceCorrespondence ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := MonotoneSubspacePair.SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [sub_eq_of_is_empty (_ ⊓ _) ⊥, sub_eq_of_is_empty (_ ⊓ _) ⊥, Sub.map_bot_1, Sub.map_bot_1, bot_sup_eq, bot_sup_eq, low_const_unit,
    low_const_unit] at this

theorem subspace_correspondence_test_columns {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, MonotoneSubspacePair.SubspaceCorrespondence ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    MonotoneSubspacePair.SubspaceCorrespondence ρ ρ' (fun _ : Unit => k) σ (exists_independent_test_columns q U ⊔ pow σ (ρ.K k)) (exists_independent_test_columns q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [exists_independent_test_columns, exists_independent_test_columns]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using subspace_correspondence_power k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (homogeneous_gradient_estimate _ (U' j))]
    refine .sup ?_ ih
    simpa only [low_const_unit, homogeneous_gradient_estimate] using (h j).map (Matrix.of fun m _ => q m j)
end place_interpolation_coeff

end Ari_102.FiniteConfigurations.MatrixIntegration_1
