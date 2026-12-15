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
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [projective_line_incidence]

private theorem sum_one_point {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem sum_projective_line_incidence (f : discriminant_error_bound p → ℝ) : ∑ x, ∑ t, f (projective_line_incidence x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, sum_one_point, projective_line_incidence,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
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
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [valuation_comparison_of_linear_forms, Matrix.det_fin_three]

theorem projective_point_matrix_entry (x : FieldValuedPoint p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (discriminant_matrix K (projective_line_incidence x t) 0) (valuation_comparison_of_linear_forms K x) =
    ![c * projective_point_matrix (exists_intermediate_field_with_indep_generators p t) 0 0, c * projective_point_matrix (exists_intermediate_field_with_indep_generators p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [projective_line_incidence, discriminant_matrix, projective_representative, valuation_comparison_of_linear_forms, projective_point_matrix, exists_intermediate_field_with_indep_generators, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [projective_line_incidence, discriminant_matrix, projective_representative, valuation_comparison_of_linear_forms, projective_point_matrix, exists_intermediate_field_with_indep_generators, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem exists_separating_vector_of_minor_ne {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem exists_separating_vector_of_distinct_points (x y : FieldValuedPoint p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (valuation_comparison_of_linear_forms K x) 2 = 1 ∧ Matrix.vecMul l (valuation_comparison_of_linear_forms K y) 2 = 0 := by
  apply exists_separating_vector_of_minor_ne
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [valuation_comparison_of_linear_forms]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [valuation_comparison_of_linear_forms, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [valuation_comparison_of_linear_forms]⟩, ⟨0, 2, by simp [valuation_comparison_of_linear_forms]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [valuation_comparison_of_linear_forms]⟩, ⟨0, 2, by simp [valuation_comparison_of_linear_forms]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [valuation_comparison_of_linear_forms, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [valuation_comparison_of_linear_forms, inj.eq_iff, Ne.symm ha]⟩

theorem eventually_plane_integral_estimate [Infinite K] {z : discriminant_error_bound p → M.F} {R : ℕ} (hz : ∀ l, is_bounded_integral_filtration (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.paired_integrals_eq_diagonal - (n + 1) * ∑ l, exists_separating_dot_product (z l) R - p * ∑ l, sum_prod_dot_product (z l) R +
      ∑ x, sum_prod_dot_product (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p fun t => z (projective_line_incidence x t)) R OnePoint.infty) ((p + 1) * R) ≤
    eta_100 (⨅ l, rational_adjoint_subspace (discriminant_matrix K l) (z l) R n : M.Sub (Mat_100 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (FieldValuedPoint p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := exists_dual_coordinate_matrices (H := valuation_comparison_of_linear_forms K) (fun x => det_derivation_normalization x) (fun x y h => exists_separating_vector_of_distinct_points x y h) q hn
  have loc := matrix_comparison_of_injective_family (M := M) (fun l => rational_adjoint_subspace (discriminant_matrix K l) (z l) R n) projective_line_incidence projective_line_incidence_injective
    (fun x => induced_coordinate_matrix (valuation_comparison_of_linear_forms K x) q n) S hS (fun x t => analytic_coordinate_submodule_1 (projective_point_matrix (exists_intermediate_field_with_indep_generators p t)) (z (projective_line_incidence x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := projective_point_matrix_entry (K := K) x t
      exact map_adjoint_subspace_le (by rw [det_projective_point_matrix]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => projective_frame_comparison (fun t => hz (projective_line_incidence x t)) le_rfl,
    Finset.sum_sub_distrib, sum_projective_line_incidence fun l => sum_prod_dot_product (z l) R] at loc
  have col : ∀ l, prime_coordinate_weight_1 (rational_adjoint_subspace (discriminant_matrix K l) (z l) R n) = (n + 1) * exists_separating_dot_product (z l) R - sum_prod_dot_product (z l) R :=
    fun l => adjoint_subspace_formula (line_matrix_det_ne_zero l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold prime_coordinate_weight_1 at loc
  rw [rank_top_eq_card, card_rational_adjoint_span] at loc
  linarith

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
