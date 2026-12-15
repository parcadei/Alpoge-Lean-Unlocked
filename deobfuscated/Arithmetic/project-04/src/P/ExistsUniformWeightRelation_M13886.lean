module

public import P.ExistsValuationAdaptedCoordinates_M78334
public import P.IdentityMatrixConstructionsEq_M58584
public import P.Core_M38654

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixFamily

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : FilteredMatrixGauge C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def matrix_presentation_of_element (R : Type) (a : C) : FiniteMatrixPresentation C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def auxiliary_matrix_polynomial (C : Type) (b : R) : FiniteMatrixPresentation C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_element_presentation : Monotone (matrix_presentation_of_element R : C → FiniteMatrixPresentation C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [matrix_presentation_of_element]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [matrix_presentation_of_element, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem monotone_auxiliary_presentation : Monotone (auxiliary_matrix_polynomial C : R → FiniteMatrixPresentation C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, le_of_identity_entry_ne_zero, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [auxiliary_matrix_polynomial, mul_apply, single_apply, one_apply, e, eq_comm]

theorem element_presentation_weight_zero (a : ι → C) : exists_valuation_adapted_coordinates r (matrix_presentation_of_element R ∘ a) = 0 := by
  have : estimate_of_single_depth_weight (matrix_presentation_of_element R ∘ a) = 0 := by
    ext x y
    simp [estimate_of_single_depth_weight, matrix_presentation_of_element]
  rw [exists_valuation_adapted_coordinates, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def mem_and_valuation_lt_one_of_specialization : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (estimate_of_single_depth_weight (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b))) (differential_elimination_bound (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)) (fromCols t 1))
def exists_uniform_weight_relation : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (estimate_of_single_depth_weight (auxiliary_matrix_polynomial C ∘ b)) (differential_elimination_bound (auxiliary_matrix_polynomial C ∘ b) 1))

theorem specialization_matrix_cost : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (mem_and_valuation_lt_one_of_specialization a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (exists_uniform_weight_relation (C := C) b t) := by
  classical
  refine mat_101 r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [mem_and_valuation_lt_one_of_specialization, exists_uniform_weight_relation, mul_apply, estimate_of_single_depth_weight, differential_elimination_bound, matrix_presentation_of_element, auxiliary_matrix_polynomial, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem extended_matrix_cost : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (exists_uniform_weight_relation (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (mem_and_valuation_lt_one_of_specialization a b t) := by
  classical
  refine mat_101 r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [mem_and_valuation_lt_one_of_specialization, exists_uniform_weight_relation, mul_apply, estimate_of_single_depth_weight, differential_elimination_bound, matrix_presentation_of_element, auxiliary_matrix_polynomial, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem matrix_cost_add_identity : sum_nat_abs_coeff_le r (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)) (fromCols t 1) =
    r.N b a t + sum_nat_abs_coeff_le r (auxiliary_matrix_polynomial C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : relation_height_data r (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)) (fromCols t 1) =
      r.N b a t + relation_height_data r (auxiliary_matrix_polynomial C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (specialization_matrix_cost r a b t) (extended_matrix_cost r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, relation_height_sub_eq, h, valuation_coordinates_add, element_presentation_weight_zero, zero_add]
  ring
end split

theorem nonempty_monotone_subspace_pair_1 : Nonempty (MonotoneSubspacePair r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (eq_zero_of_pos_def_sylvester r).exists_complete_strict_rank_quotient
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ),
      Fin_101.eta_100 (M := M) (exists_independent_test_columns t (U ∘ τ)) = sum_nat_abs_coeff_le r τ t := fun τ t => by
    rw [exists_independent_test_columns, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toCompleteStrictRank, U ∘ matrix_presentation_of_element R, U ∘ auxiliary_matrix_polynomial C, hU.comp monotone_element_presentation, hU.comp monotone_auxiliary_presentation, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← map_complementary_minor, ← identity_matrix_constructions_eq, ← M.rel_map, test_columns_map_mul, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (Fin_101.rel_ne_top_of_generic_fiberwise _ _) ENNReal.coe_ne_top, Fin_101.relative_rank_eq_sub le_sup_right,
    ← test_columns_append_eq_sup, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, matrix_cost_add_identity]
  simp

end Ari_102.FiniteConfigurations.MatrixFamily
