import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace subst_eval_nonvanishing_condition

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_nested_witt_coordinate (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (l : Fin s ⊕ Fin r) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_geometric_bound_of_generators (γ := γ) (φ := φ) l) = z.x l := by
  simp [eval_nested_mv_polynomial, exists_geometric_bound_of_generators, filtered_witt_construction]

theorem eval_distance_polynomial (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (distance_sq_extrapolation_bound (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [eval_nested_mv_polynomial, distance_sq_extrapolation_bound, filtered_witt_construction]

theorem eval_gap_polynomial (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (a : Bool) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (eventually_norm_sub_fderiv_le_second_variable (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [eval_nested_mv_polynomial, eventually_norm_sub_fderiv_le_second_variable, filtered_witt_construction]

theorem eval_size_polynomial (c : γ → F) (z : WeightedLevelRepresentation s r φ F) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [eval_nested_mv_polynomial, size, filtered_witt_construction]

theorem eval_matrix_entry_poly (c : γ → F) (z : WeightedLevelRepresentation s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    eval_nested_mv_polynomial c (filtered_witt_construction z) (matrix_entry_poly (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [eval_nested_mv_polynomial, matrix_entry_poly, filtered_witt_construction]

end subst_eval_nonvanishing_condition

open subst_eval_nonvanishing_condition in
theorem subst_eval_ne_zero_of_conditions : subst_eval_nonvanishing_condition := by
  intro hF blo_104 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU h_loc_2086
  rw [exists_denominator_of_polynomial_relation, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show split_index_polynomial P 𝓛 (.inl l) = exists_geometric_bound_of_generators l from rfl, eval_nested_witt_coordinate]
    exact hU.1 l
  · rw [show split_index_polynomial P 𝓛 (.inr (.inl a)) = eventually_norm_sub_fderiv_le_second_variable a from rfl, eval_gap_polynomial]
    exact (hU.2.1 a).1
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, eval_size_polynomial]
    exact (hU.2.1 true).2
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inr (.inl j)))) = split_index_polynomial_1 P j from rfl,
      (hF s r φ 𝓛.γ F P c (filtered_witt_construction z) z fun l k => (eval_distance_polynomial c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      matrix_entry_poly j f (i, i) from rfl, eval_matrix_entry_poly]
    exact (hU.2.2 j).2 f i
  · rw [show split_index_polynomial P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = etale_jacobian_matrix 𝓛 from rfl,
      ← blo_104 s r φ F 𝓛 c (filtered_witt_construction z)]
    simpa only [eval_nested_witt_coordinate] using h_loc_2086

end w_arith.FixedDegree_1
