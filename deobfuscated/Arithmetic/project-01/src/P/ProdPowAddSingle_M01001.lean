import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses PolynomialSubstitution_12

namespace polynomial_composition_condition_2

variable {s r : ℕ} {φ : Type}

theorem prod_pow_add_single_1 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : polynomial_variable_type_1 s r φ → R) (i₀ : polynomial_variable_type_1 s r φ) (n : ℕ) :
    ∏ i, F i ^ PolynomialSubstitution_12.parametrization_of_codim_one i₀ n i = F i₀ ^ n := by
  simp [PolynomialSubstitution_12.parametrization_of_codim_one, pow_ite]

theorem valuation_le_of_differential_comparison {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) (D W : ℕ) :
    κ.coordinate_pow_mem_of_homogeneous_system D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_nat_abs_le_sq {κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.valuation_weight_bound W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem variable_exponent_le_place_degree [Fintype φ] [DecidableEq φ] {P : SplitIndexSystem s r φ} {D W T θ g : ℕ}
    (hP : P.RankLevelSizeBounds W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : polynomial_variable_type_1 s r φ) : variable_exponent P D W j f i ≤ place_degree_bound g := by
  obtain ⟨-, -, -, h_loc_1720, hG, -⟩ := hP
  have h1 := valuation_le_of_differential_comparison (P.shape f) D W
  have h2 := sum_nat_abs_le_sq (h_loc_1720 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : polynomial_variable_type_1 s r φ) n, PolynomialSubstitution_12.parametrization_of_codim_one i₀ n i ≤ n := fun i₀ n => by
    unfold PolynomialSubstitution_12.parametrization_of_codim_one
    split_ifs <;> omega
  have hk : variable_exponent P D W j f i ≤ (P.shape f).coordinate_pow_mem_of_homogeneous_system D W + P.G j := by
    have h5 := hs (branch_index (P.shape f).real) ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W)
    have abv_100 := hs distinguished_variable (P.G j)
    simp only [variable_exponent, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold place_degree_bound
  nlinarith

theorem split_polynomial_evaluation_formula [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ variable_exponent P D W j f i =
      eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^ (P.shape f).coordinate_pow_mem_of_homogeneous_system D W *
        eval_nested_mv_polynomial c x (size (P.shape f).real) ^ P.G j := by
  simp only [variable_exponent, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_add_single_1]
  cases (P.shape f).real
  · simp [split_index_polynomial, branch_index, size]
  · simp only [↓reduceIte, prod_pow_add_single_1]
    simp [split_index_polynomial, branch_index, distinguished_variable, size]

end polynomial_composition_condition_2

open polynomial_composition_condition_2 in
theorem polynomial_composition_property : polynomial_composition_condition_2 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_loc_4613 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_loc_4613
  have hden : E * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^ place_degree_bound g = 1 := by
    rw [mul_comm, ← hE]
    simp [exists_denominator_of_polynomial_relation, map_prod, map_pow]
  have key := hFE R (polynomial_variable_type_1 s r φ) (fun i => eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i)) (place_degree_bound g)
    (variable_exponent P D W j f) E (eval_nested_mv_polynomial c x (coordinate_poly_1 P 𝓛 D T j f))
    (fun i => variable_exponent_le_place_degree hP (by omega) j f i) hden
  rw [split_polynomial_evaluation_formula] at key
  calc z.β (some j) f * u ^ κ.coordinate_pow_mem_of_homogeneous_system D W * v ^ P.G j
      = E * (eval_nested_mv_polynomial c x (coordinate_poly_1 P 𝓛 D T j f) * ∏ i, eval_nested_mv_polynomial c x (split_index_polynomial P 𝓛 i) ^
          (place_degree_bound g - variable_exponent P D W j f i)) * (eval_nested_mv_polynomial c x (eventually_norm_sub_fderiv_le_second_variable (P.shape f).real) ^
          (P.shape f).coordinate_pow_mem_of_homogeneous_system D W * eval_nested_mv_polynomial c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, weighted_level_of_coordinates, option_coordinate_poly, exists_affine_germ_fraction, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = eval_nested_mv_polynomial c x (coordinate_poly_1 P 𝓛 D T j f) := key
    _ = _ := by simp [z, weighted_level_of_coordinates, coordinate_poly_1, map_prod, map_pow]

end w_arith.FixedDegree_1
