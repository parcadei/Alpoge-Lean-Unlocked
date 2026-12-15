import P.Core_M46214
import P.ExistsUniformTraceBound_M44118

open MvPolynomial

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith
open Ari_102.Pri_101.PolynomialElimination_2

private theorem eval_witt_lift_eq_frobenius_eval {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (integer_witt_lift p K z) (disjoint_average_norm_dist_bounds p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (integer_witt_lift p K z)).comp (disjoint_average_norm_dist_bounds p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (ev_variable (integer_witt_lift p K z) _).trans (integer_witt_lift_coeff_zero z l)
  exact DFunLike.congr_fun h f

private theorem theta_elimination_bound (hS : negligible_height_estimates) (hT : polynomial_reduction_conclusion) (h_loc_18809 : polynomial_reduction_hypothesis_1)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : BoundedSpecialization j r m D N)
    (hk : cubic_place_bound r N κ ≤ k) (hB : 2 ≤ B) (hC : The_100 r m D N κ)
    (h_loc_4318 : DifferentialHypotheses (bid_100 r) (Fin 3) (Place_1 r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (co_mul_vec_eq_map_of_real_mul_vec : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (h_loc_1568 : Real.log (AbcStatement_1.naturalRadical_1 (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hlo_110 : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      co_mul_vec_eq_map_of_real_mul_vec hc hlo_110 h_loc_1568
  have val_151 : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold cubic_place_bound at hk
    linarith
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) val_151
  have h_loc_7240 := hS r k B (4 * Real.log c) val_151 (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have first_period_eq : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have h_loc_21204 : w_arith.derivation_finset_prod ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold w_arith.derivation_finset_prod
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, h_loc_18412, hkp, hF⟩ := h_loc_4318 (4 * Real.log c) z (rational_shadow_estimate r) (exists_alg_closed_valuation_extension r)
      (place_degree_bound r m D κ) τ
    (recursive_weight_bound_1 D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨h_loc_7240.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨h_loc_7240.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    first_period_eq h_loc_21204
  have hK := h_loc_18809 p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [eval_witt_lift_eq_frobenius_eval] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => h_loc_18412 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => h_loc_18412 (dvd_mul_of_dvd_right h _)
  have h_le_7069 : ((b : ℤ) : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p _).1 hpb
  have h_le_8713 : ((a : ℤ) : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ^ p ^ m +
      ((b : ℤ) : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h_le_7069) h_le_8713) h0

theorem polynomial_extension_comparison_holds : polynomial_extension_comparison := by
  intro hS hT h_loc_18809 j r m D N κ k B hj hr hm hDN hG hk hB hC h_loc_4318 a b c ha hb co_mul_vec_eq_map_of_real_mul_vec hc hBc
  by_contra h_loc_7723
  have h_loc_1568 := not_lt.1 h_loc_7723
  rcases le_total a b with hab | hba
  · exact theta_elimination_bound hS hT h_loc_18809 hj hr hm hDN hG hk hB hC h_loc_4318 ha hab co_mul_vec_eq_map_of_real_mul_vec hc hBc h_loc_1568
  · refine theta_elimination_bound hS hT h_loc_18809 hj hr hm hDN hG hk hB hC h_loc_4318 hb hba co_mul_vec_eq_map_of_real_mul_vec.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
