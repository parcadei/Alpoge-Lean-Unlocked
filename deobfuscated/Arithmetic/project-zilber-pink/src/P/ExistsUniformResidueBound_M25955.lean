import P.PowerSeriesEvaluationCondition_M24435
import P.ExistsIntermediateFieldWithIndepGenera_M95694

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.E
open Matrix PolynomialMethods PolynomialMethods.K PolynomialMethods.AckermannBounds_1 PolynomialMethods.K.P Submodule

variable {s : Sc} {i j k R : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {q : ℚ}
theorem exists_uniform_residue_bound {A : Matrix σ τ ℚ} (h : ∀ x y, is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) (A x y)) : BoundedProjectionData ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
theorem exists_bounded_projective_scaling (s : Sc) (n : ℕ) {j : ℕ} [h : MapComplexityBound ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by first | decide | omega) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining n) q :=
  (exists_uniform_bound_of_small_sq_integral s n (h := h) l : dependent_automorphy_entries ℚ _ q) ()
instance inst_matrix_inverse_regularity [DecidableEq σ] [ScaleDominates s (Fintype.card σ) k] {A : Matrix σ σ ℚ} [h : BoundedProjectionData ℚ s A i] : BoundedProjectionData ℚ s A⁻¹ (max k i + 7) := exists_uniform_residue_bound fun x y => by
  have : BoundedProjectionData ℚ s (A.updateRow y (Pi.single x 1)) (i + 1) := exists_uniform_residue_bound fun a b => by
    rw [updateRow_apply]
    split_ifs <;> exact exists_bounded_projective_scaling s _
  have : BoundedProjectionData ℚ s A.det (max k i + 3) := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  exact exists_bounded_projective_scaling s _
theorem exists_bounded_annihilator_rat (h : q.num.natAbs ≤ R) (h' : q.den ≤ R) : is_dependent_over_set R q := by
  refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, fun e => ?_, ?_, fun i => ?_, by simp⟩
  · simpa [-map_natCast, -eq_intCast] using congrArg (Polynomial.coeff · 1) e
  · rw [Polynomial.natDegree_sub_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (q.pos.trans_le h'))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> rw [abs_le] <;> omega
variable (arithmetic_valuation_condition_holds : arithmetic_valuation_condition)
include arithmetic_valuation_condition_holds
theorem graded_fraction_filtration_bound (h : is_dependent_over_set R q) : q.den ≤ R ∧ |q.num| ≤ R := (arithmetic_valuation_condition_holds R q (dependent_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem abs_int_le_of_dependent {z : ℤ} (h : is_dependent_over_set R (z : ℚ)) : |z| ≤ R := (graded_fraction_filtration_bound arithmetic_valuation_condition_holds h).2
theorem den (h : is_dependent_over_set R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos (graded_fraction_filtration_bound arithmetic_valuation_condition_holds h).1
  exact ⟨c * q.num, by rw [e]; push_cast; linear_combination -(c : ℚ) * q.den_mul_eq_num⟩
omit arithmetic_valuation_condition_holds
theorem iterate_bound_add (a b R : ℕ) : A a (A b R) = A (a + b) R := (Function.iterate_add_apply _ _ _ _).symm
theorem exists_bounded_degree_coefficients (w : countable_fiber_bound_principle) (definable_coordinate_bounds : local_valuation_condition_9) (B : ContainsSpecialLinear_1 R) {β : Type} [WeightedAutomorphyFactor ℝ β] [ScaleDominates (coordinate_row_pairing B) (smooth_transition_chain_rule ℝ β) i] {S : β → Prop} (h : HasBoundedRelationComplexity complex_series_value (coordinate_row_pairing B) (fun _ => S) i) {x : β} (m : S x)
    (c : {x | S x}.Countable) : BoundedProjectionData ℝ (coordinate_row_pairing B) x (i + 5) := by
  have := (w Unit β _ ((coordinate_row_pairing B).definable_vector_combination (i + 2)) (o097893 _ _ _) (o097893 _ _ _) (fun _ p => S p.2) (h.comp (Unit × β) Prod.snd _).up.h () () x m).2 c
  rw [show A 2 ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining (i + 2)) = (coordinate_row_pairing B).arithmetic_function_family_of_intertwining (i + 4) from (iterate_bound_add 2 (i + 2) R).trans (congrArg (A · R) (by omega))] at this
  exact ⟨((coordinate_row_pairing B).resolution_step_of_smooth (i + 4)).symm ▸ definable_coordinate_bounds.2.1 Unit β _ ((coordinate_row_pairing B).definable_vector_combination (i + 4)) (o097893 _ _ _) (o097893 _ _ _) () x (·.elim) this.1⟩
end ArithmeticAlgebra.E
