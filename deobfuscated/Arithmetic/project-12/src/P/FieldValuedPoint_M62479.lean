module

public import P.ExistsMinimalPrimeSeparators_M07587
public import P.CoordinateWeightEqSumDifferences_M76413

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev discriminant_error_bound : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev FieldValuedPoint : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def projective_line_incidence : FieldValuedPoint p → OnePoint (ZMod p) → discriminant_error_bound p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem projective_line_incidence_injective (x : FieldValuedPoint p) : Function.Injective (projective_line_incidence x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [projective_line_incidence]

theorem sum_projective_line_incidence (f : discriminant_error_bound p → ℝ) : ∑ x, ∑ t, f (projective_line_incidence x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, projective_line_incidence, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def discriminant_matrix (l : discriminant_error_bound p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => projective_representative p x.1 x.2

theorem line_matrix_det_ne_zero (l : discriminant_error_bound p) : (discriminant_matrix K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [discriminant_matrix]
  · induction j using OnePoint.rec <;> simp [discriminant_matrix, projective_representative, Matrix.det_fin_three]

variable (K) in
def valuation_comparison_of_linear_forms : FieldValuedPoint p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem det_derivation_normalization (x : FieldValuedPoint p) : (valuation_comparison_of_linear_forms K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [valuation_comparison_of_linear_forms, Matrix.det_fin_three]
  · simp [valuation_comparison_of_linear_forms, Matrix.det_fin_three]

theorem projective_point_matrix_entry (x : FieldValuedPoint p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (discriminant_matrix K (projective_line_incidence x t) 0) (valuation_comparison_of_linear_forms K x) =
    ![c * projective_point_matrix (exists_intermediate_field_with_indep_generators p t) 0 0, c * projective_point_matrix (exists_intermediate_field_with_indep_generators p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [discriminant_matrix, projective_line_incidence, valuation_comparison_of_linear_forms, exists_intermediate_field_with_indep_generators, projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [discriminant_matrix, projective_representative, projective_line_incidence, valuation_comparison_of_linear_forms, exists_intermediate_field_with_indep_generators, projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [discriminant_matrix, projective_representative, projective_line_incidence, valuation_comparison_of_linear_forms, exists_intermediate_field_with_indep_generators, projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [discriminant_matrix, projective_representative, projective_line_incidence, valuation_comparison_of_linear_forms, exists_intermediate_field_with_indep_generators, projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem exists_separating_vector_of_minor_ne {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem exists_separating_vector_of_distinct_points (x y : FieldValuedPoint p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (valuation_comparison_of_linear_forms K x) 2 = 1 ∧ Matrix.vecMul l (valuation_comparison_of_linear_forms K y) 2 = 0 := by
  refine exists_separating_vector_of_minor_ne ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [valuation_comparison_of_linear_forms]
  · induction j using OnePoint.rec <;> simp [valuation_comparison_of_linear_forms] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [valuation_comparison_of_linear_forms] at h₁ h₂
  · simp_all [valuation_comparison_of_linear_forms, Prod.ext_iff]

theorem eventually_plane_integral_estimate [Infinite K] {z : discriminant_error_bound p → M.F} {R : ℕ} (hz : ∀ l, is_bounded_integral_filtration (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.paired_integrals_eq_diagonal - (n + 1) * ∑ l, exists_separating_dot_product (z l) R - p * ∑ l, sum_prod_dot_product (z l) R +
      ∑ x, sum_prod_dot_product (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p fun t => z (projective_line_incidence x t)) R OnePoint.infty) ((p + 1) * R) ≤
    eta_100 (⨅ l, rational_adjoint_subspace (discriminant_matrix K l) (z l) R n : M.Sub (Mat_100 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (FieldValuedPoint p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := exists_dual_coordinate_matrices (det_derivation_normalization (K := K)) exists_separating_vector_of_distinct_points q hn
  have key := matrix_comparison_of_injective_family (fun l => rational_adjoint_subspace (discriminant_matrix K l) (z l) R n) projective_line_incidence projective_line_incidence_injective
    (fun x => induced_coordinate_matrix (valuation_comparison_of_linear_forms K x) q n) S hS (fun x t => analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (z (projective_line_incidence x t)) R q)
    fun x t => map_adjoint_subspace_le (by rw [det_projective_point_matrix]; exact one_ne_zero) (projective_point_matrix_entry x t).choose_spec _ R q n
  have line : ∀ l, prime_coordinate_weight_1 (rational_adjoint_subspace (discriminant_matrix K l) (z l) R n) = (n + 1) * exists_separating_dot_product (z l) R - sum_prod_dot_product (z l) R := fun l =>
    adjoint_subspace_formula (line_matrix_det_ne_zero l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => projective_frame_comparison (fun t => hz (projective_line_incidence x t)) le_rfl, Finset.sum_sub_distrib,
    sum_projective_line_incidence fun l => sum_prod_dot_product (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, prime_coordinate_weight_1, rank_top_eq_card, card_rational_adjoint_span] at key
  linarith

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
