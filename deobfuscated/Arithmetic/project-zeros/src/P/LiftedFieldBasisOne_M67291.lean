module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.MatrixFamilyPairingComm_M10674
public import P.IsIntegralOfPrimeLocalTests_M70436
public import P.PadicComplexValuation_M68977
public import P.ExistsBoundAfterMatrixMap_M75375

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_matrix_bound_2

variable {p : ℕ} [Fact p.Prime]

theorem lifted_field_basis_one (σ : Type) [Fintype σ] [DecidableEq σ] : IntegralDifferentialBasis (1 : Matrix σ σ (witt_vector_ring p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (witt_vector_ring p)) α l).coeff 0) = fun α => Pi.single α (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IntegralDifferentialBasis
  rw [key]
  convert (Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem nonpos_of_quadratic_epsilon_bound {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem cone_pairing_error_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y'| ≤ isi_100 x * ε + (isi_100 y + ε) * ε := by
  have first : |matrix_family_bilinear_form x y - matrix_family_bilinear_form x y'| ≤ isi_100 x * ε :=
    (pairing_sub_profile_bound x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (matrix_norm_nonneg x))
  have hny : isi_100 y' ≤ isi_100 y + ε := by
    have := dist_triangle y' y 0
    simp only [MetricCone.isi_100] at *
    linarith
  have second : |matrix_family_bilinear_form x y' - matrix_family_bilinear_form x' y'| ≤ (isi_100 y + ε) * ε := by
    rw [matrix_family_pairing_comm x y', matrix_family_pairing_comm x' y']
    exact (pairing_sub_profile_bound y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((matrix_norm_nonneg y').trans hny))
  calc |matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y'| = |(matrix_family_bilinear_form x y - matrix_family_bilinear_form x y') + (matrix_family_bilinear_form x y' - matrix_family_bilinear_form x' y')| := by ring_nf
    _ ≤ |matrix_family_bilinear_form x y - matrix_family_bilinear_form x y'| + |matrix_family_bilinear_form x y' - matrix_family_bilinear_form x' y'| := abs_add_le _ _
    _ ≤ isi_100 x * ε + (isi_100 y + ε) * ε := add_le_add first second

end residue_matrix_bound_2

open residue_matrix_bound_2 in
theorem modular_matrix_bound_holds : residue_matrix_bound_2 := by
  intro h_loc_4797 p _ _ W n ζ ξ κ _ _ hex h_loc_17530 trace_bound_of_entry_bounds A σ _ _ _ _ Z w a b int_109 hw
  obtain ⟨κ₁, l, h_ne_zero_31⟩ := hex.zeta
  obtain ⟨E, hE, h_loc_19040⟩ := trace_bound_of_entry_bounds (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (witt_vector_ring p)))
    (fun i => if i then a else b) int_109 hw fun _ => lifted_field_basis_one σ
  have hG := h_ne_zero_31.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) - G| ≤
      (isi_100 (ξ Z w a) + isi_100 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := h_loc_19040 ε hε
    have h_loc_13932 : ∀ c : σ × Fin n → ℝ≥0, SquareCornerBounds (induced_element_map hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (induced_element_map hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_loc_17530.base E c hE] at h
      exact (h_loc_4797 p W.M fun _ => induced_element_map hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have adjoin_bound_of_polynomial_relation := h_loc_13932 a (by simpa using hN true)
    have pulled_back_operator_condition := h_loc_13932 b (by simpa using hN false)
    have hip : matrix_family_bilinear_form (induced_element_map hΦ (ζ E a)) (induced_element_map hΦ (ζ E b)) = G := by
      rw [Fin_101.pairing_map_map]; exact hG
    have := cone_pairing_error_bound (ξ Z w a) (ξ Z w b) _ _ adjoin_bound_of_polynomial_relation pulled_back_operator_condition
    rw [hip] at this
    nlinarith
  have h0 := nonpos_of_quadratic_epsilon_bound (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
