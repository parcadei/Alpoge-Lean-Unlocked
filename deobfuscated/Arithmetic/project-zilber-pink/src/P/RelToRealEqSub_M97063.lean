module
public import P.Core_M91773
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem unit_gradient_eq_scalar_matrix_map (q : R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem gradient_one_eq_self (U : M.Sub Unit) : U.homogeneous_gradient_estimate (fun _ : Unit => 1) = U := by rw [unit_gradient_eq_scalar_matrix_map, one_smul, map_one_1]
theorem gradient_estimate_sup (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    is_unit_of_specialized_block_matrix v U = (U false).homogeneous_gradient_estimate (fun j => v j false) ⊔ (U true).homogeneous_gradient_estimate fun j => v j true := by
  simp only [is_unit_of_specialized_block_matrix, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem specialized_block_unit_eq (U : M.Sub Unit) : is_unit_of_specialized_block_matrix (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [is_unit_of_specialized_block_matrix] using gradient_one_eq_self U
theorem block_specialization_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (fromCols v v') (Sum.elim U U') = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v' U' := by
  rw [is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem identity_block_eq_power [DecidableEq ρ] (U : M.Sub Unit) : is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_scalar_family_iff.1 hx
    refine aeval_mem_submodule_pow.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => homogeneous_gradient_estimate (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (mem_scalar_family_iff.2 ⟨x i, aeval_mem_submodule_pow.1 hx i, rfl⟩)
end int_102.Sub

theorem MatrixExpression.exists_relation_variable_specialization {R : Type} [CommRing R] {A B : Type} {M : int_102.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : MatrixExpression R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) :
    ∃ e' : MatrixExpression R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | sum_index_submodule _ _ ih₁ ih₂ =>
    exact ⟨.sum_index_submodule ih₁.choose ih₂.choose, by simp only [MatrixExpression.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [MatrixExpression.eval, ih.choose_spec]⟩
  | presentation_condition_combine t _ _ ih₁ ih₂ =>
    exact ⟨.presentation_condition_combine t ih₁.choose ih₂.choose,
      by simp only [MatrixExpression.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem MatrixExpression.exists_matrix_expression_sup {R : Type} [CommRing R] {A : Type} {M : int_102.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : MatrixExpression R A Unit, e.eval U = U a ⊔ U b := by
  have exists_theta_mem_mul_with_smul_identity : matrix_row_condition (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ exists_theta_mem_mul_with_smul_identity
     (MatrixExpression.sum_index_submodule (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [MatrixExpression.eval, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]

namespace Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relation_ne_top_1 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (N := T.toCommensurableSublatticeFamily) ⟨S, hS⟩ ⟨S', hS'⟩
theorem rel_to_real_eq_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (S ⊔ S') - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' := by
  rw [CommensurableSublatticeFamily.density_sub_eq_relative_difference (N := T.toCommensurableSublatticeFamily) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.toRelativeSubmoduleMeasure.rel_sup_right_1, T.ree_100 le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem eq_of_chart_density_le (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toCommensurableSublatticeFamily.chart_density_strict_mono ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem transform_mem_of_mem_1 (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.L ι := T.matrix_mem φ S hS
theorem group_factorization_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.C ι := T.matrix_card_le ι (transform_mem_of_mem_1 φ hS)
theorem le_factorized_value (φ : ℝ) (S : T.Sub ι) : S ≤ T.exists_group_factorization φ S := le_sup_left
theorem group_factorization_monotone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.exists_group_factorization φ' S ≤ T.exists_group_factorization φ S :=
  sup_le_sup_left (span_power_bound_antitone_1 h origin_mem_unit_cone_1) S
theorem mem_lattice_of_uniform_bound (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_group_factorization φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.mem_valuation_subring_of_is_integral_2 ι
  rw [mem_iff_relative_measure_ne_top hS, T.relative_measure_eq_of_le _ origin_mem_unit_cone_1 _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.o.pow ι ⊔ T.exists_group_factorization 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.toRelativeSubmoduleMeasure.rel_sup_right_1]
  change T.rel _ (T.exists_group_factorization n S) ≤ _
  rw [← ENNReal.ofReal_toReal (relation_ne_top_1 ho (transform_mem_of_mem_1 n hS)), rel_to_real_eq_sub ho (transform_mem_of_mem_1 n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toCommensurableSublatticeFamily.chart_density_strict_mono ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (transform_mem_of_mem_1 n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (transform_mem_of_mem_1 0 hS)⟩) (sup_le_sup_left (group_factorization_monotone (Nat.cast_nonneg n) S) _)
end Closed_1

end Ari_102
