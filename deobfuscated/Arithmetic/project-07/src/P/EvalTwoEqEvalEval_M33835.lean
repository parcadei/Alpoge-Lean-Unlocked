module
public import P.WeightedLinearOperator_M29572

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

namespace polynomial_krull_dimension_bound_2

theorem eval_two_eq_eval_eval (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem polynomial_ne_zero_of_condition {G : ℚ[X][X]} (hG : rational_bivariate_condition G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def fiber_product_action (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem coordinate_map_injective (a b : ℤ) : Function.Injective (fiber_product_action a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [fiber_product_action, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end polynomial_krull_dimension_bound_2

open polynomial_krull_dimension_bound_2 in
theorem polynomial_krull_dimension_estimate : polynomial_krull_dimension_bound_2 := by
  intro V bound polynomial_matrix_ring_spec finite_polynomial_matrix_spec h_arg_1421 matrix_polynomial_spec bivariate_evaluation_holds bivariate_degree_estimate jacobian_minor_criterion_1 h_arg_87 r g h_loc_21209
    hg G a b N hG exists_weighted_homogeneous_monic_relation ⟨e, he, h_loc_17065⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (bounded_integer_pairs G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have h_loc_9110 : rational_bivariate_condition G₁ := h_arg_1421 G a b hG
  have h_loc_14292 : rational_bivariate_degree_condition G₁ e := matrix_polynomial_spec G a b e h_loc_17065
  have h_loc_12837 : bivariate_order_condition G₁ r := finite_polynomial_matrix_spec G a b r exists_weighted_homogeneous_monic_relation
  have h_loc_16351 := hfin.image (fiber_product_action a b)
  have hcard : (bounded_integer_pairs G a b N).ncard = h_loc_16351.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ h_loc_16351, Set.ncard_image_of_injective _ (coordinate_map_injective a b)]
  rw [hcard]
  refine bound g 2 hg N hN {weighted_linear_operator G₁} h_loc_16351.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (bivariate_degree_estimate G₁ r h_loc_12837).trans h_loc_21209
  · exact jacobian_minor_criterion_1 G₁ (polynomial_ne_zero_of_condition h_loc_9110)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, h_loc_7781, hpb, h_arg_213, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact h_loc_7781
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact h_arg_213
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun i => ((fiber_product_action a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [exists_ad_nilpotent_eigenvector_of_row_pairings, bivariate_evaluation_holds ℚ G₁, eval_two_eq_eval_eval, hG₁, polynomial_matrix_ring_spec]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have tan_101 : MvPolynomial.aeval q (weighted_linear_operator G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, bivariate_evaluation_holds ℚ[X] G₁] at tan_101
      obtain ⟨h0, h1⟩ := h_arg_87 G₁ e (q 0) (q 1) h_loc_9110 h_loc_14292 he tan_101
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
