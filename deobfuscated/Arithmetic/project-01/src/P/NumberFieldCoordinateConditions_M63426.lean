import P.EventuallyAndOfFieldExtensions_M06824
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le
open MvPolynomial
def rel_index_eq_map_mul_ker {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive OrthogonalTripotentDecomposition : Type
  | add | mul | one
  | not (φ : OrthogonalTripotentDecomposition) | and (φ ψ : OrthogonalTripotentDecomposition) | ex (φ : OrthogonalTripotentDecomposition) | all (φ : OrthogonalTripotentDecomposition)
  | exists_polynomial_lift_with_support (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : OrthogonalTripotentDecomposition)
def OrthogonalTripotentDecomposition.IsSaturated_1 (K : Type) [Field K] : OrthogonalTripotentDecomposition → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.IsSaturated_1 K n e
  | .and φ ψ, n, e => φ.IsSaturated_1 K n e ∧ ψ.IsSaturated_1 K n e
  | .ex φ, n, e => ∃ e', φ.IsSaturated_1 K n (rel_index_eq_map_mul_ker e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.IsSaturated_1 K (Nat.pair n.unpair.1 i) e
  | .exists_polynomial_lift_with_support f r _ _ φ, n, e => φ.IsSaturated_1 K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def Num_100 {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : OrthogonalTripotentDecomposition, ∀ a e, P a e ↔ φ.IsSaturated_1 ℂ (enc a) e
def polynomial_saturation_criterion_1 : Prop := ∀ (φ : OrthogonalTripotentDecomposition) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.IsSaturated_1 K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def ultrafilter_weight_splitting_principle : Prop := ∀ (φ : OrthogonalTripotentDecomposition) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.IsSaturated_1 ℂ (n w) (rel_index_eq_map_mul_ker c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.IsSaturated_1 ℂ (n w) (rel_index_eq_map_mul_ker c e)
def computable_window_witness_bound : Prop := ∀ P : ℕ × ℕ → E → Prop, Num_100 (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive model_pair_subobject | n | k | e
abbrev HasComplexityBound : model_pair_subobject → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev PadicComplexRealization := RecursiveComplexity.ComplexityInterpretation HasComplexityBound
def sum_sq_norm_inner_matrix_mul_vec_eq (M : PadicComplexRealization) (a : ℕ) : M.T .n := M.exists_exponential_counting_parameters (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def eigenvalue_valuation_eq_of_integral_left_mul (M : PadicComplexRealization) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (sum_sq_norm_inner_matrix_mul_vec_eq M i)
def AuxiliarySizeBounds (M : PadicComplexRealization) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.matrix_reduction_of_auxiliary_bounds (a := .k) (1 : ℂ)
def mv_polynomial_relation_condition : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → RecursiveComplexity.IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (sum_sq_norm_inner_matrix_mul_vec_eq M a) (sum_sq_norm_inner_matrix_mul_vec_eq M b) = sum_sq_norm_inner_matrix_mul_vec_eq M (f a b)) ∧
  RecursiveComplexity.IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ x a, M.partial_derivative_relations (a := .n) (b := .n) (· < ·) x (sum_sq_norm_inner_matrix_mul_vec_eq M a) ↔ ∃ i < a, x = sum_sq_norm_inner_matrix_mul_vec_eq M i
def power_series_valuation_hypothesis : Prop := RecursiveComplexity.IntegralMatrixHypotheses fun M : PadicComplexRealization => (∃ F : Field (M.T .k), AuxiliarySizeBounds M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, eigenvalue_valuation_eq_of_integral_left_mul M e i = v i
def saturation_equivalence_for_tripotent_data : Prop := ∀ φ : OrthogonalTripotentDecomposition, RecursiveComplexity.IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ F : Field (M.T .k), AuxiliarySizeBounds M F → ∀ a e,
  M.partial_derivative_relations (a := .n) (b := .e) (φ.IsSaturated_1 ℂ) (sum_sq_norm_inner_matrix_mul_vec_eq M a) e ↔ @OrthogonalTripotentDecomposition.IsSaturated_1 _ F φ a (eigenvalue_valuation_eq_of_integral_left_mul M e)
def multivariate_polynomial_condition_52 : Prop := mv_polynomial_relation_condition → power_series_valuation_hypothesis → saturation_equivalence_for_tripotent_data
def polynomial_relation_hypothesis_13 : Prop := RecursiveComplexity.computable_list_condition_2 → polynomial_saturation_criterion_1 → ultrafilter_weight_splitting_principle → mv_polynomial_relation_condition → power_series_valuation_hypothesis → saturation_equivalence_for_tripotent_data → computable_window_witness_bound
end estimate_le_of_index_le
