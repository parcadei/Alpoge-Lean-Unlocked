import P.ExistsGeometricBoundOfGenerators_M29086

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12

namespace auxiliary_scalar_identities

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem single_matrix_valuation_le (i i' : polynomial_variable_type_1 s r φ) (n : ℕ) : parametrization_of_codim_one i n i' ≤ n := by
  unfold parametrization_of_codim_one; split_ifs <;> omega

theorem prod_pow_add_single_1 (F : polynomial_variable_type_1 s r φ → R) (i : polynomial_variable_type_1 s r φ) (n : ℕ) :
    ∏ i', F i' ^ parametrization_of_codim_one i n i' = F i ^ n := by
  simp only [parametrization_of_codim_one, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem split_index_degree_estimate (hfe : multivariate_polynomial_condition_21) (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1)
    (k : polynomial_variable_type_1 s r φ → ℕ) (hk : ∀ i, k i ≤ place_degree_bound g) (a : Poly 𝓛.γ s r φ) :
    E * eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g k a) * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ k i =
      eval_nested_mv_polynomial c x a := by
  have hD : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [mul_comm, ← hE, exists_denominator_of_polynomial_relation, map_prod]
    simp only [map_pow]
  have h := hfe R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g) k E
    (eval_nested_mv_polynomial c x a) hk hD
  rw [exists_affine_germ_fraction, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem is_unit_eval_split_polynomial (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R) (hE : eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1)
    (i : polynomial_variable_type_1 s r φ) : IsUnit (eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) := by
  have hu : IsUnit (eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [exists_denominator_of_polynomial_relation, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold place_degree_bound; positivity)).1
      (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem split_index_polynomial_branch (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (a : Bool) :
    split_index_polynomial P 𝓛 (branch_index a) = eventually_norm_sub_fderiv_le_second_variable a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem split_polynomial_ambient_index (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (l : Fin s ⊕ Fin r) :
    split_index_polynomial P 𝓛 (ambient_index l) = exists_geometric_bound_of_generators l := rfl

end auxiliary_scalar_identities

open auxiliary_scalar_identities in
theorem auxiliary_scalar_identities_hold : auxiliary_scalar_identities := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ place_degree_bound g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold place_degree_bound; omega
  have key := split_index_degree_estimate hfe P 𝓛 g c x E hE
  refine ⟨by simp [weighted_level_of_coordinates, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have shifted_commutator_sandwich_eq_zero := key (parametrization_of_codim_one (branch_index (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (single_matrix_valuation_le _ i _).trans (by omega)) (source_coordinate_polynomial P 𝓛 f l)
    have mul_106 := key (parametrization_of_codim_one (ambient_index l) 1 + parametrization_of_codim_one (branch_index (P.shape f).real)
        (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (single_matrix_valuation_le _ i _) (single_matrix_valuation_le _ i _)).trans (by omega))
      (target_coordinate_polynomial P 𝓛 f l)
    have e1 : eval_nested_mv_polynomial c x (source_coordinate_polynomial P 𝓛 f l) = eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l) *
        eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [source_coordinate_polynomial, map_mul, map_pow]
    have e2 : eval_nested_mv_polynomial c x (target_coordinate_polynomial P 𝓛 f l) =
        eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [target_coordinate_polynomial, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at shifted_commutator_sandwich_eq_zero
    rw [e2] at mul_106
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_add_single_1, split_index_polynomial_branch,
      split_polynomial_ambient_index, pow_one] at shifted_commutator_sandwich_eq_zero mul_106
    have hu := (is_unit_eval_split_polynomial P 𝓛 g c x E hE (branch_index (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [split_index_polynomial_branch] at hu
    have map_partial_sum : eval_nested_mv_polynomial c x (variable_substitution_1 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one (branch_index (P.shape f).real) ((P.shape f).e l).toNat)
        (source_coordinate_polynomial P 𝓛 f l)) := rfl
    have exists_unique_adic_variable_lift : eval_nested_mv_polynomial c x (variable_substitution_1 P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g (parametrization_of_codim_one (ambient_index l) 1 +
        parametrization_of_codim_one (branch_index (P.shape f).real) (-(P.shape f).e l).toNat) (target_coordinate_polynomial P 𝓛 f l)) := rfl
    dsimp only [weighted_level_of_coordinates]
    rw [map_partial_sum, exists_unique_adic_variable_lift]
    refine ⟨by rw [← shifted_commutator_sandwich_eq_zero]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, shifted_commutator_sandwich_eq_zero, mul_106]
  · have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := key 0 (fun i => Nat.zero_le _) (parameter_polynomial P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    have antilinear_part_eq : eval_nested_mv_polynomial c x (option_coordinate_poly P 𝓛 D W T e t g none f) =
      eval_nested_mv_polynomial c x (exists_affine_germ_fraction P 𝓛 g 0 (parameter_polynomial P 𝓛 e t f)) := rfl
    dsimp only [weighted_level_of_coordinates]
    rw [antilinear_part_eq, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, parameter_polynomial, map_pow]
