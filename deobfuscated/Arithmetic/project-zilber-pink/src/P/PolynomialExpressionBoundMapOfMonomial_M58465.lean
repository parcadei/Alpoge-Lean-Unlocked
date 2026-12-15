module
public import P.ExistsMapOfAevalEqZeroIff_M96923
import P.ExistsHomogeneousPair_M42316
import P.WeightPairingOfTwistedConjugacy_M99451

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def polynomial_expression_bound_map_of_monomials (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem linear_generator_homogeneous (v : Fin 3) : (polynomial_expression_bound_map_of_monomials K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem homogeneous_generator_product_pow (G' : ℕ) : ((polynomial_expression_bound_map_of_monomials K 1 * polynomial_expression_bound_map_of_monomials K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((linear_generator_homogeneous (K := K) 1).mul (linear_generator_homogeneous 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem filtered_piece_le_homogeneous_image {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (wed_100 : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (polynomial_expression_bound_map_of_monomials K 1 * polynomial_expression_bound_map_of_monomials K 2) ^ G' = h * q₁ + polynomial_expression_bound_map_of_monomials K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl wed_100
  · exact Alg_101.exists_homogeneous_decomposition h0 hh h1 h2
  · exact Alg_101.exists_homogeneous_pair h0 hh h1 h2

variable (p K m) in
def assemble_coefficient_data (G' : ℕ) : Pol_101 K (seven_component_weight (m + 1)) := exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K ((polynomial_expression_bound_map_of_monomials K 1 * polynomial_expression_bound_map_of_monomials K 2) ^ G'))

theorem assembled_coefficients_mem_filtration (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    assemble_coefficient_data p K m G' ∈ weight_filtration_1 p _ K ω (τ * (2 * G')) := by
  have h := Alg_101.adjoint_average_mem_weight_filtration (p := p) (m := m) (homogeneous_generator_product_pow (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem eval_witt_lift_ne_zero [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (integer_witt_lift p K z) (assemble_coefficient_data p K m G') ≠ 0 := by
  have projection_intertwines_matrix : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : WittCoordinateLift p (Fin 7) K)).comp ((trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K z)).comp ((exists_map_of_aeval_eq_zero_iff p K m).comp (disjoint_average_norm_dist_bounds p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Alg_101.initial_term_of_variable,
      Alg_101.weight_polynomial_succ, finite_place_approximation, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow projection_intertwines_matrix, add_zero]
  have exi_115 : ev K _ (integer_witt_lift p K z) (assemble_coefficient_data p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((polynomial_expression_bound_map_of_monomials K 1 * polynomial_expression_bound_map_of_monomials K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, eval_translate_witt, WittCoordinateLift.map_integer_witt_lift, add_zero]
    rfl
  rw [exi_115]
  have coordinate_height_bound_one : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero coordinate_height_bound_one hz2)

theorem polynomial_subspace_estimate_1 [CharP K p] {v : Fin 3} (wed_100 : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (Pol_101 K (exponent_vector 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ weight_filtration_1 p _ K 1 μ)
    (hc : disjoint_average_norm_dist_bounds p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ weight_filtration_1 p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (Pol_101 K (seven_component_weight (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ weight_filtration_1 p _ K 1 (2 * G' + θ) → R ∈ weight_filtration p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {4, 5, 6}) θ →
      R ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0, 1}) (4 * θ) → exists_map_of_aeval_eq_zero_iff p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : Pol_101 K (seven_component_weight (m + 1))} (hQ : Q ∈ weight_filtration p _ K 1 θ) :
    assemble_coefficient_data p K m G' * Q ∈ 𝒦 ⊔ (weighted_component_submodule p K m v (3 * θ) ⊓ uniform_projective_property p _ K N) ⊔ (weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) g ⊓ uniform_projective_property p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := filtered_piece_le_homogeneous_image h0 hh wed_100 h1 h2
  have hsplit : assemble_coefficient_data p K m G' * Q =
      exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K h * disjoint_average_norm_dist_bounds p _ K q₁) * Q + exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K (polynomial_expression_bound_map_of_monomials K v)) ^ G * (exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K q₂) * Q) := by
    rw [assemble_coefficient_data, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have h_mem_2421 : disjoint_average_norm_dist_bounds p _ K q₁ ∈ weight_filtration_1 p (exponent_vector 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ weight_filtration_1 p _ K 1 (δ : ℝ), x = P * A},
        exists_map_of_aeval_eq_zero_iff p K m (x * disjoint_average_norm_dist_bounds p _ K q₁) * Q ∈ 𝒦 ⊔ (weighted_component_submodule p K m v (3 * θ) ⊓ uniform_projective_property p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * disjoint_average_norm_dist_bounds p _ K q₁ ∈ weight_filtration_1 p (exponent_vector 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ mul_mem_weight_filtration_add_2 hA h_mem_2421
        rw [mul_assoc]
        exact Alg_101.weight_filtration_mul_1 v (hμ hP) hA' (fun R hR₁ hR₂ h_loc_19996 => hK P hP R hR₁ hR₂ h_loc_19996) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have h_mem_1643 : exists_map_of_aeval_eq_zero_iff p K m (disjoint_average_norm_dist_bounds p _ K q₂) ∈ weight_filtration_1 p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      Alg_101.adjoint_average_mem_weight_filtration hq₂ le_rfl le_rfl
    have hW := mul_mem_weight_filtration_of_mixed_mem h_mem_1643 hQ
    have h_le_4422 : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := Alg_101.weighted_power_mul_mem (m := m) v hg h_le_4422 hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end Ari_102.Pri_101.PolynomialElimination_2
