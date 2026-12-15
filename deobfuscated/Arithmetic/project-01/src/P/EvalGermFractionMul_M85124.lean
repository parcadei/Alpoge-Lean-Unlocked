import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace scaled_coordinate_evaluation

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem eval_germ_fraction_mul (hF : multivariate_polynomial_condition_21) (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r)
    (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R)
    (hden : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 a) = eval_nested_mv_polynomial c x a := by
  have hE : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [exists_denominator_of_polynomial_relation, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) 0 E
    (eval_nested_mv_polynomial c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [exists_affine_germ_fraction, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end scaled_coordinate_evaluation

open scaled_coordinate_evaluation in
theorem scaled_coordinate_evaluation_holds : scaled_coordinate_evaluation := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, SplitIndexSystem.eval2_pderiv_sum_smul_map, weighted_level_of_coordinates, variable_substitution_1, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (eval_germ_fraction_mul hF P 𝓛 c x E hden _).symm

end w_arith.FixedDegree_1
