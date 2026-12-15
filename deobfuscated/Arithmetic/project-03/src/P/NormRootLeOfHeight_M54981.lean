import P.ExpNatLeThreePow_M48616
import P.ExistsBoundedCounterexampleCondition_M63798
import P.RealLaurentSpecialization_M15772
import P.NumberFieldHeightZeroLe_M43384

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem norm_root_le_of_height {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, number_field_height (q.coeff i) ≤ h) {y : ℂ}
    (hy : (q.map σ).eval y = 0) :
    ‖y‖ ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
  have hG : (1 : ℝ) ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q.natDegree])
      (one_le_pow₀ (by norm_num))
  by_cases hy1 : ‖y‖ ≤ 1
  · exact hy1.trans hG
  have hy0 : y ≠ 0 := fun h0 => hy1 (by simp [h0])
  letI : Invertible y := invertibleOfNonzero hy0
  have hr : q.reverse ≠ 0 := mt reverse_eq_zero.1 hq
  have h_loc_1577 : ∀ i, number_field_height (q.reverse.coeff i) ≤ h := fun i => by
    rw [coeff_reverse]
    exact hh _
  have h_loc_23522 : (q.reverse.map σ).eval y⁻¹ = 0 := by
    rw [eval_map]
    have h1 := (eval₂_reverse_eq_zero_iff σ y q).2 (by rwa [eval_map] at hy)
    simpa [invOf_eq_inv] using h1
  have hb := field_degree_condition_holds K σ q.reverse h hr h_loc_1577 y⁻¹ (inv_ne_zero hy0) h_loc_23522
  have hpos : 0 < ((q.reverse.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [norm_inv, one_div, inv_le_inv₀ hpos hy'] at hb
  have exists_weighted_homogeneous_monic_relation : (q.reverse.natDegree : ℝ) + 1 ≤ (q.natDegree : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (reverse_natDegree_le q) 1
  calc ‖y‖ ≤ _ := hb
    _ ≤ _ := by gcongr

theorem eval_embedding_ne_zero_of_large {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, number_field_height (q.coeff i) ≤ h) {x : ℝ}
    (hx : ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) < x) :
    q.eval₂ σ (x : ℂ) ≠ 0 := by
  intro h0
  have h1 := norm_root_le_of_height σ hq hh (y := (x : ℂ)) (by rwa [eval_map])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self x]

theorem height_exponent_eval_le {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D₀ h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (j : K)
    (hc : ∀ i, number_field_height ((c i).eval j) ≤ h) :
    number_field_height ((exponent_sum_polynomial D₀ c e).eval j) ≤
      positivity_height_bound ((2 * positivity_threshold s D₀) ^ s) (positivity_cutoff s D₀) (skolem_positivity_bound s m D₀ h) := by
  rw [specialized_charpoly_leading_coeff]
  have hH := (extension_dimension_condition_holds K (Fin s → Fin (2 * positivity_threshold s D₀)) (positivity_cutoff s D₀)
    (skolem_positivity_bound s m D₀ h) (exponent_polynomial_matrix D₀ (fun i => (c i).eval j) e)
    (nat_degree_exponent_matrix_le D₀ _ e) (height_exponent_matrix_coeff_le D₀ h _ e he hc)).1
  have hcard : Fintype.card (Fin s → Fin (2 * positivity_threshold s D₀)) = (2 * positivity_threshold s D₀) ^ s := by simp
  rw [hcard] at hH
  exact hH _ _

end w_arith.Roth_1.Positivity_1
