import P.BihomogeneousComplexityBounds_M40798
import P.IntegralCoordinateHeightEstimate_M69883

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Fintype (card)

namespace prime_bound_of_siegel_step_1

theorem quartic_le_majorant_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem four_mul_le_majorant {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := quartic_le_majorant_1 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem degree_mul_scale_add_one_le_sq {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end prime_bound_of_siegel_step_1

open prime_bound_of_siegel_step_1 w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_lift_condition in
theorem siegel_prime_bound : prime_bound_of_siegel_step_1 := by
  intro hL a G G' exists_square_parameter_configuration witt_bound_of_growth_duality bound model_lifting_principles_1 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := exists_square_parameter_configuration.1
  have hmono := hG.1
  have exists_weighted_homogeneous_monic_relation : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_le_2070 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_loc_5765⟩ := witt_bound_of_growth_duality n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', h_loc_8860, hk'⟩ := h_loc_5765 k κ A
  set integral_and_residue_independent : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ integral_and_residue_independent := by omega
  obtain ⟨ρ, hρ, h_loc_3471⟩ := model_lifting_principles_1 γ α β σ den num e u n (max k k') A A κ E integral_and_residue_independent Q r hσ hn hsize
    (effective_form_bound_mono hden (by omega)) (fun l => effective_form_bound_mono (hnum l) (by omega)) hr
  have h1 := four_mul_le_majorant hG g
  have h2 := four_mul_le_majorant hG (G g)
  have h3 := four_mul_le_majorant hG (G (G g))
  have h4 := four_mul_le_majorant hG (G (G (G g)))
  have h5 := four_mul_le_majorant hG (G (G (G (G g))))
  have abv_100 := four_mul_le_majorant hG (G (G (G (G (G g)))))
  have h7 := four_mul_le_majorant hG (G (G (G (G (G (G g))))))
  have h_loc_9582 := four_mul_le_majorant hG (G (G (G (G (G (G (G g)))))))
  have h_loc_102 := four_mul_le_majorant hG (G (G (G (G (G (G (G (G g))))))))
  have height_pair_one : t ≤ G (G g) := ht.trans (hmono (by omega))
  have complex_derivative_eq : A ≤ G (G (G g)) := (degree_mul_scale_add_one_le_sq (by omega) height_pair_one).trans (quartic_le_majorant_1 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have h_le_1526 : E + k' ≤ G (G (G (G (G g)))) := h_loc_8860.trans (hmono hsum)
  have h_le_2200 : integral_and_residue_independent ≤ G (G (G (G (G (G g))))) := by omega
  have polynomial_matrix_identity_2 : G integral_and_residue_independent ≤ G' g := by
    refine (hmono h_le_2200).trans (le_trans ?_ (exists_square_parameter_configuration.2 g))
    have field_condition_of_matrix_valuation : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [field_condition_of_matrix_valuation]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G integral_and_residue_independent := by positivity
  have h_lt_505 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) polynomial_matrix_identity_2) h_lt_505.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm extended_function_family
  have blo_104 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.local_log_height)) h_lt_505.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (translated_modular_norm.integer_invariant_nonneg (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_loc_3471 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.height_bound_composition.integral_coordinate_height_estimate hL hP (le_max_left _ _) polynomial_matrix_identity_2 blo_104.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_loc_18412 h_loc_15074
    exact witt_polynomial_comparison (hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (exists_weighted_homogeneous_monic_relation _ _) (fun l => h_le_2070 l _ _) h_loc_15074 hτ
      (extended_function_family p s (lt_of_le_of_lt (le_max_left _ _) hp) h_loc_18412)) (le_max_right _ _)

end w_arith.RelativeForm_1
