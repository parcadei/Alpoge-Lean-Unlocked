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
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [matrix_presentation_of_element]⟩
  ext c
  simp [matrix_presentation_of_element, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem monotone_auxiliary_presentation : Monotone (auxiliary_matrix_polynomial C : R → FiniteMatrixPresentation C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [auxiliary_matrix_polynomial], ?_⟩
  ext k c
  simp [auxiliary_matrix_polynomial, mul_apply, single_apply, one_apply] <;> grind

theorem element_presentation_weight_zero (a : ι → C) : exists_valuation_adapted_coordinates r (matrix_presentation_of_element R ∘ a) = 0 := by
  have : estimate_of_single_depth_weight (matrix_presentation_of_element R ∘ a) = 0 := by ext x y; simp [estimate_of_single_depth_weight, matrix_presentation_of_element]
  rw [exists_valuation_adapted_coordinates, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def mem_and_valuation_lt_one_of_specialization : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (estimate_of_single_depth_weight (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)))
    (differential_elimination_bound (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)) (fromCols t 1))
def exists_uniform_weight_relation : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (estimate_of_single_depth_weight (auxiliary_matrix_polynomial C ∘ b)) (differential_elimination_bound (auxiliary_matrix_polynomial C ∘ b) 1))

theorem specialization_matrix_cost : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (mem_and_valuation_lt_one_of_specialization a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (exists_uniform_weight_relation (C := C) b t) := by
  classical
  refine mat_101 r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [mem_and_valuation_lt_one_of_specialization, exists_uniform_weight_relation, estimate_of_single_depth_weight, differential_elimination_bound, matrix_presentation_of_element, auxiliary_matrix_polynomial, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem extended_matrix_cost : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (exists_uniform_weight_relation (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (mem_and_valuation_lt_one_of_specialization a b t) := by
  classical
  refine mat_101 r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [mem_and_valuation_lt_one_of_specialization, exists_uniform_weight_relation, estimate_of_single_depth_weight, differential_elimination_bound, matrix_presentation_of_element, auxiliary_matrix_polynomial, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem matrix_cost_add_identity : sum_nat_abs_coeff_le r (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)) (fromCols t 1) =
    r.N b a t + sum_nat_abs_coeff_le r (auxiliary_matrix_polynomial C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : relation_height_data r (Sum.elim (matrix_presentation_of_element R ∘ a) (auxiliary_matrix_polynomial C ∘ b)) (fromCols t 1) =
      r.N b a t + relation_height_data r (auxiliary_matrix_polynomial C ∘ b) 1 :=
    ((specialization_matrix_cost r a b t).antisymm (extended_matrix_cost r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [sum_nat_abs_coeff_le, sum_nat_abs_coeff_le, e, valuation_coordinates_add, element_presentation_weight_zero, zero_add, add_tsub_assoc_of_le (adapted_coordinate_bound_le_height r _ _)]
end split

theorem nonempty_monotone_subspace_pair_1 : Nonempty (MonotoneSubspacePair r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (eq_zero_of_pos_def_sylvester r).exists_complete_strict_rank_quotient
  have bounded_multiplier_of_rational_matrix {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → FiniteMatrixPresentation C R) (q : Matrix κ ι ℚ) :
      Fin_101.eta_100 (exists_independent_test_columns q (U ∘ τ)) = sum_nat_abs_coeff_le r τ q := by
    rw [exists_independent_test_columns, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toCompleteStrictRank, U ∘ matrix_presentation_of_element R, U ∘ auxiliary_matrix_polynomial C, hU.comp monotone_element_presentation, hU.comp monotone_auxiliary_presentation,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, exists_complementary_rank_minor p K = (exists_independent_test_columns 1 K).exi_108 p := fun K => by
    rw [identity_matrix_constructions_eq, map_complementary_minor, Matrix.one_mul]
  rw [e, ← RelativeSubmoduleMeasure.rel_map_eq_rel_preimage, test_columns_map_mul, ← RelativeSubmoduleMeasure.rel_sup_right_1,
    ← ENNReal.toReal_eq_toReal_iff' (Fin_101.rel_ne_top_of_generic_fiberwise _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    Fin_101.relative_rank_eq_sub le_sup_right, ← test_columns_append_eq_sup, ← Sum.comp_elim, bounded_multiplier_of_rational_matrix, bounded_multiplier_of_rational_matrix,
    matrix_cost_add_identity]
  simp

end Ari_102.FiniteConfigurations.MatrixFamily
