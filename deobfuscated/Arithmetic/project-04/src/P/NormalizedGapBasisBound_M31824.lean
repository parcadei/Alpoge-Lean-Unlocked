module
public import P.ThetaCoordinatesNeZero_M09210

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix UpperHalfPlane

namespace PrimeModUnits

private lemma abs_coord_le_six_of_dot_bound {v : Fin 3 → ℤ} (wed_100 : v ⬝ᵥ v ≤ 38) (i : Fin 3) : |v i| ≤ 6 := by
  simp only [dotProduct, Fin.sum_univ_three] at wed_100
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2)
  have hi : v i * v i ≤ 38 := by fin_cases i <;> simp <;> nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma short_vectors_eq_of_mod_eq {p : ℕ} (hp : 20 ≤ p) {v w : Fin 3 → ℤ} (wed_100 : v ⬝ᵥ v ≤ 38)
    (hw : w ⬝ᵥ w ≤ 38) (h : (fun i => (v i : ZMod p)) = fun i => (w i : ZMod p)) : v = w := by
  funext i
  have hd : (p : ℤ) ∣ w i - v i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have h_loc_18471 := abs_coord_le_six_of_dot_bound wed_100 i
  have hwi := abs_coord_le_six_of_dot_bound hw i
  have hlt : |w i - v i| < p := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp
    rw [abs_lt] at *; rw [abs_le] at h_loc_18471 hwi; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hlt]

private lemma normalized_gap_basis_bound (h : period_coordinate_integral_q_expansion) {p n : ℕ} [Fact p.Prime]
    {κ : (Fin 3 → ℤ) → ℤ} (hp : 20 ≤ p) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    (hκ : modular_weight_condition_1 n κ) (v₀ : Fin 3 → ℤ) (wed_100 : v₀ ⬝ᵥ v₀ = 2 * n) (abv_100 : (6 : ℤ) ∣ ∑ i, v₀ i) :
    ∃ (x : Fin 3 → ZMod p) (τ : ℍ), period_coordinate_value κ τ x ≠ 0 := by
  have h_le_8507 : (2 * n : ℤ) ≤ 38 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨b, hb, analytic_polynomial_condition_of_special_linear⟩ := h p n κ hp hn hκ (fun i => (v₀ i : ZMod p))
  have h_loc_513 : b 0 = κ v₀ := by
    rw [analytic_polynomial_condition_of_special_linear, finsum_eq_single _ v₀]
    · rw [finsum_eq_if, ite_eq_left ⟨wed_100, rfl⟩]
    · intro w hw
      rw [finsum_eq_if, ite_eq_right]
      rintro ⟨exists_norm_reduction, hwx⟩
      exact hw (short_vectors_eq_of_mod_eq hp (exists_norm_reduction ▸ h_le_8507) (wed_100 ▸ h_le_8507) hwx)
  have h_loc_8506 : κ v₀ ≠ 0 := by
    intro h0
    have := hκ.1 v₀
    rw [ite_eq_left ⟨abv_100, by rw [wed_100]⟩, h0] at this
    norm_num at this
  refine ⟨fun i => (v₀ i : ZMod p), ?_⟩
  by_contra szp_100
  push Not at szp_100
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ τ : ℍ, HasSum (fun m => (b m : ℂ) • Function.Periodic.qParam p τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) := by
    intro τ
    simpa [smul_eq_mul, szp_100 τ] using (hb τ).2
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hpos hsum
  have h_loc_19828 : ((b 0 : ℤ) : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact h_loc_8506 (by rw [← h_loc_513]; exact_mod_cast h_loc_19828)

end PrimeModUnits

open PrimeModUnits in
theorem matrix_condition_of_prime_residues (h : period_coordinate_integral_q_expansion) : theta_coordinates_ne_zero := by
  intro p n _ κ hp hn hκ
  rcases hn with rfl | rfl | rfl | rfl
  · exact normalized_gap_basis_bound h hp (by norm_num) hκ ![1, -1, 0] (by decide) (by decide)
  · exact normalized_gap_basis_bound h hp (by norm_num) hκ ![3, 2, 1] (by decide) (by decide)
  · exact normalized_gap_basis_bound h hp (by norm_num) hκ ![4, -3, -1] (by decide) (by decide)
  · exact normalized_gap_basis_bound h hp (by norm_num) hκ ![6, 1, -1] (by decide) (by decide)

end w_arith.Variants_1.is_surjective_mod_prime
