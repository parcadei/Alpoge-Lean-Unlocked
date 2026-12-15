module
public import P.LocalNumberFieldValuationCondition_M62110
import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness
open NumberField

namespace condition_at_finite_places
variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}

private def local_reconstruction_weight (𝒜 : V.PolynomialReconstructionConditions q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.FieldValuedPoint F) (w : Place_1 F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.value_1 (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem norm_value_le_reconstruction_weight (𝒜 : V.PolynomialReconstructionConditions q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.value_1 (𝒜.t i j)) ≤ local_reconstruction_weight 𝒜 P w i := by
  unfold local_reconstruction_weight
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem reconstruction_weight_le (𝒜 : V.PolynomialReconstructionConditions q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.FieldValuedPoint F) (w : Place_1 F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ B) : local_reconstruction_weight 𝒜 P w i ≤ B := by
  unfold local_reconstruction_weight
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem exists_local_reconstruction (𝒜 : V.PolynomialReconstructionConditions q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.FieldValuedPoint F) (w : Place_1 F) : ∃ i, 𝒜.local_reconstruction_condition P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, stable_subspace_of_commuting_span⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (local_reconstruction_weight 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (norm_value_le_reconstruction_weight 𝒜 P w i j).trans
    ((stable_subspace_of_commuting_span i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (reconstruction_weight_le 𝒜 P w i' hB h))

end condition_at_finite_places

open condition_at_finite_places in
theorem valuation_condition_of_product_formula : condition_at_finite_places := by
  intro h_loc_19222 h_arg_8610 k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := h_loc_19222 k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.value_1 (f (exists_local_reconstruction 𝒜 P w).choose))),
    ?_⟩
  exact h_arg_8610 k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (exists_local_reconstruction 𝒜 P w).choose_spec, rfl⟩

end w_arith.MonotoneChainCompleteness
