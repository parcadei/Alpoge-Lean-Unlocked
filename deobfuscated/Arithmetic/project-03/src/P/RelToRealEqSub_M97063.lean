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
  rw [homogeneous_gradient_estimate]
  congr 1
  ext
  simp
theorem gradient_one_eq_self (U : M.Sub Unit) : U.homogeneous_gradient_estimate (fun _ : Unit => 1) = U := by rw [unit_gradient_eq_scalar_matrix_map, one_smul, map_one_1]
theorem gradient_estimate_sup (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    is_unit_of_specialized_block_matrix v U = (U false).homogeneous_gradient_estimate (fun j => v j false) ⊔ (U true).homogeneous_gradient_estimate fun j => v j true := by
  simp [is_unit_of_specialized_block_matrix, sup_comm]
theorem specialized_block_unit_eq (U : M.Sub Unit) : is_unit_of_specialized_block_matrix (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [is_unit_of_specialized_block_matrix] using gradient_one_eq_self U
theorem block_specialization_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (fromCols v v') (Sum.elim U U') = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v' U' := by
  simp only [is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem identity_block_eq_power [DecidableEq ρ] (U : M.Sub Unit) : is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (map_monomial_1 _ (pow_unit_1 U).ge).trans (map_pow_le_pow_1 _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => homogeneous_gradient_estimate (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine mem_scalar_family_iff.2 ⟨x i, aeval_mem_submodule_pow.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end int_102.Sub

theorem MatrixExpression.exists_relation_variable_specialization {R : Type} [CommRing R] {A B : Type} {M : int_102.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : MatrixExpression R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : MatrixExpression R A ι) :
    ∃ e' : MatrixExpression R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | sum_index_submodule _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.sum_index_submodule b, by simp only [MatrixExpression.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [MatrixExpression.eval, ha]⟩
  | presentation_condition_combine t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.presentation_condition_combine t b, by simp only [MatrixExpression.eval, ha, hb]⟩

theorem MatrixExpression.exists_matrix_expression_sup {R : Type} [CommRing R] {A : Type} {M : int_102.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : MatrixExpression R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((MatrixExpression.gen a).sum_index_submodule (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [MatrixExpression.eval, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]

namespace Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relation_ne_top_1 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle_1 S _ S')

theorem rel_to_real_eq_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (S ⊔ S') - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' := by
  rw [← chart_density_sub ((T.L ι).sup_mem hS hS') hS', exists_common_coordinate_indexing, T.rel_sup_right_1, T.ree_100 le_sup_right]
  simp

theorem eq_of_chart_density_le (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing S) : S = S' := by
  by_contra eva_108
  exact (T.toCommensurableSublatticeFamily.chart_density_strict_mono ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne eva_108)).not_ge h

theorem transform_mem_of_mem_1 (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.L ι := T.matrix_mem φ S hS
theorem group_factorization_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.exists_group_factorization φ S ∈ T.C ι := T.matrix_card_le ι (transform_mem_of_mem_1 φ hS)
theorem le_factorized_value (φ : ℝ) (S : T.Sub ι) : S ≤ T.exists_group_factorization φ S := le_sup_left
theorem group_factorization_monotone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.exists_group_factorization φ' S ≤ T.exists_group_factorization φ S :=
  sup_le_sup_left (span_power_bound_antitone_1 h origin_mem_unit_cone_1) S

theorem mem_lattice_of_uniform_bound (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_group_factorization φ S)) : S ∈ T.L ι := by
  rw [mem_iff_relative_measure_ne_top hS, T.relative_measure_eq_of_le _ origin_mem_unit_cone_1 S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_group_factorization 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.exists_group_factorization φ S ≤ T.exists_group_factorization 0 S := group_factorization_monotone φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ T.exists_group_factorization 0 S :=
    sup_le (sup_le (le_sup_of_le_right (zero_stage_eq_self origin_mem_unit_cone_1).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.rel_monotone_left e _).trans ?_
  have h₀ := transform_mem_of_mem_1 0 hS
  have h₁ := transform_mem_of_mem_1 φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (relation_ne_top_1 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (rel_to_real_eq_sub h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end Closed_1

end Ari_102
