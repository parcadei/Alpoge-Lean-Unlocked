import P.DerivationFinsetProd_M31363
import P.PadicComplexValuation_M14512

set_option autoImplicit false
namespace PolynomialMethods.N
variable {F : ℕ → ℕ} {α : Type} [preserves_invariant_tensors α] {c : α} {j R a : ℕ} {x : ℝ}
theorem ack_le_field_coordinate_bound (g : GradedFractionGenerators F) (b : ℕ) : ack 6 b ≤ F b :=
  (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (g.le b)
theorem scaled_from_cols_weight_le (g : GradedFractionGenerators F) : Sc F := ⟨g.mono, fun b => (exi_138 b).trans (ack_le_field_coordinate_bound g b)⟩
theorem dominates_ackermann_of_graded_generators (g : GradedFractionGenerators F) : DominatesAckermann F := ⟨ack_le_field_coordinate_bound g⟩
set_option synthInstance.checkSynthOrder false in
instance [h : HasComplexityBound F 99 R c] : NormalizedWeightCoordinates (mem_succ_of_bounded_iteration F) R c := ⟨h.le⟩
instance [Sc F] : Sc (mem_succ_of_bounded_iteration F) := inferInstanceAs (Sc (valuation_le_aeval_pow F (98 + 1)))
theorem le_iteration_bound [Sc F] (R : ℕ) : F R ≤ mem_succ_of_bounded_iteration F R := le_expanded_bound_of_level_le 98 _
instance [Sc F] [s : DominatesAckermann F] : DominatesAckermann (mem_succ_of_bounded_iteration F) := ⟨fun b => (s.le b).trans (le_iteration_bound b)⟩
theorem graded_generators_iterate (g : GradedFractionGenerators F) : GradedFractionGenerators (mem_succ_of_bounded_iteration F) := have := scaled_from_cols_weight_le g; ⟨g.mono.iterate 99, fun R => (g.le R).trans (le_iteration_bound R)⟩
theorem graded_generators_derivation_prod (g : GradedFractionGenerators F) : GradedFractionGenerators (derivation_finset_prod F) := by
  have s := scaled_from_cols_weight_le g
  have m : ∀ {a b}, a ≤ b → ∀ R, F^[a] R ≤ F^[b] R := fun h => Function.monotone_iterate_of_id_le (le_expanded_bound_of_level_le (F := F) 1) h
  exact ⟨fun a b h => (valuation_bound_mono_3 _ h).trans (m (g.mono h) b), fun R => (g.le R).trans (m (Nat.one_le_two_pow.trans (s.le R)) R)⟩
theorem auxiliary_value_le_iteration_bound (a : ℕ) [h : NormalizedWeightCoordinates (mem_succ_of_bounded_iteration F) R a] : a ≤ mem_succ_of_bounded_iteration F R := Nat.cast_le.1 h.le
def Le (F : ℕ → ℕ) (j R a : ℕ) : Prop := a ≤ F^[j] R
def abs_le_iterate (F : ℕ → ℕ) (j R : ℕ) (x : ℝ) : Prop := |x| ≤ (F^[j] R : ℕ)
theorem Le.reindex_bounded_family [h : HasComplexityBound F j R a] : Le F j R a := Nat.cast_le.1 h.le
theorem abs_le_iterate.reindex_bounded_family [h : HasComplexityBound F j R x] : abs_le_iterate F j R x := h.le
theorem Le.sum_sq_norm_inner_matrix_mul_vec_eq (h : Le F j R a) : NormalizedWeightCoordinates (valuation_le_aeval_pow F j) R a := factorial_exp_bound_le_log_sum h
theorem abs_le_iterate.sum_sq_norm_inner_matrix_mul_vec_eq (h : abs_le_iterate F j R x) : NormalizedWeightCoordinates (valuation_le_aeval_pow F j) R x := ⟨h⟩
theorem contains_special_linear_of_shift (R : ℕ) : ContainsSpecialLinear_1 (R + 65536) := le_add_self

end PolynomialMethods.N
