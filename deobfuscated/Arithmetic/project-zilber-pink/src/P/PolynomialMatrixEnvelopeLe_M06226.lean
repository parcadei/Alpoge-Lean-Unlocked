import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ScaledObservablePreservesInvariantTens_M68622
import P.IdempotentGlueMul_M58693
import P.PrimeWindowOfMap_M07667
import P.ExistsCommonPolynomialDenominator_M63649
import P.PadicComplexValuation_M14512

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open Matrix

theorem ack_shift_le_growth {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := PolynomialMethods.N.exi_138 m
  omega
theorem polynomial_matrix_envelope_le {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : PolynomialMatrix_4.E k R ≤ A 1 R :=
  (PolynomialMatrix_4.G.iteration_le_ack_five (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (ack_shift_le_growth h))
theorem residue_error_bound_le_growth {n R : ℕ} (hR : ContainsSpecialLinear_1 R) (hn : n ≤ R) : SiegelGeometry.N.dist_le_of_rare_residue_error n ≤ A 1 R := by
  have := PolynomialMatrix_4.G.reduced_period_matrix_mono (R := R) (g := n) hR hn
  have := polynomial_matrix_envelope_le (k := 1) (R := R) (by unfold ContainsSpecialLinear_1 at hR; omega) (by norm_num)
  omega
theorem differential_height_data_antitone {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : SiegelGeometry.DifferentialHeightData c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    SiegelGeometry.DifferentialHeightData c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem finite_geometry_bound : pos_def_congruence_height_data := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := PolynomialMethods.W.invariant_subspace_isometry SiegelGeometry.N.number_field_polynomial_condition_holds_15 SiegelGeometry.nondegenerate_matrix_conditions_hold n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < SiegelGeometry.N.dist_le_of_rare_residue_error n := by exact_mod_cast SiegelGeometry.N.residue_error_bound_pos n
  have r1 : (SiegelGeometry.N.dist_le_of_rare_residue_error n : ℝ) ≤ A 1 R := by exact_mod_cast residue_error_bound_le_growth hR hn
  exact ⟨P, χ, differential_height_data_antitone w (by positivity) (one_div_le_one_div_of_le tendsto_inv_pow_at_top_zero r1)⟩

end PolynomialMethods.multivariate_polynomial_condition_29
