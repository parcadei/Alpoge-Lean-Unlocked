module
public import P.MultivariatePolynomialCondition_M84517

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def scaled_frequency (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def theta_term_1 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (scaled_frequency N p ⬝ᵥ τ *ᵥ scaled_frequency N p)) -
    2 * Real.pi * I * (scaled_frequency N p ⬝ᵥ z)

private lemma uniformization_level_mul (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • weierstrass_uniformization_point τ p q =
      weierstrass_uniformization_point τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [weierstrass_uniformization_point, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma theta_coordinate_translation (hQ : differential_continuity_condition_9) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    theta_coordinates N τ (z + (N : ℂ) • weierstrass_uniformization_point τ p q) =
      exp (theta_term_1 N τ p z) • theta_coordinates N τ z := by
  funext c
  simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [uniformization_level_mul, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (scaled_frequency N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [scaled_frequency, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, theta_term_1]
  unfold scaled_frequency
  push_cast
  ring

private lemma exists_affine_complex_representation (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma exists_double_period_translation (hI : exists_double_period_translation_1) {τ : Matrix (Fin g) (Fin g) ℂ}
    {z z' : Fin g → ℂ} (hτ : Siegel_1 τ) (h : theta_data_equivalent 2 τ τ z z') :
    ∃ p q : Fin g → ℤ, z' = z + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q := by
  obtain ⟨p, q, hpq⟩ := hI g τ z z' hτ h
  exact ⟨p, q, by rw [hpq, Nat.cast_ofNat]⟩

theorem differentiable_polynomial_estimate : affine_theta_exponential_factor_criterion := by
  intro hD hV hI hQ hE g τ τ' R b hτ hτ' h_loc_758
  have h2 : (0 : ℕ) < 2 := by norm_num
  have h_loc_5346 : 2 ∣ 2 := dvd_refl 2
  have lie_103 : (2 : ℕ) ≠ 0 := by norm_num
  choose κ h_loc_8506 hκ using h_loc_758
  have hθ : ∀ z, theta_coordinates 2 τ z ≠ 0 := fun z => hV g 2 τ z h2 h_loc_5346 hτ
  have hcomp : ∀ z c, the_102 2 τ z c ≠ 0 →
      κ z = the_102 2 τ' (R *ᵥ z + b) c / the_102 2 τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, the_102 2 τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have exi_115 : ∀ᶠ z in nhds z0, the_102 2 τ z c ≠ 0 :=
      (hD g 2 τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => the_102 2 τ' (R *ᵥ z + b) c) z0 :=
      ((hD g 2 τ' c hτ').comp (exists_affine_complex_representation R b)) z0
    have hden : DifferentiableAt ℂ (fun z => the_102 2 τ z c) z0 := hD g 2 τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [exi_115] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        theta_coordinates 2 τ' (R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q)) =
        (κ (z + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q) * exp (theta_term_1 2 τ p z) / κ z) •
          theta_coordinates 2 τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q) =
          R *ᵥ (z + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, theta_coordinate_translation hQ lie_103 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [h_loc_8506 z]
    obtain ⟨p', q', hpq⟩ := exists_double_period_translation hI (z := R *ᵥ 0 + b)
      (z' := R *ᵥ 0 + b + R *ᵥ (((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q)) hτ'
      ⟨_, div_ne_zero (mul_ne_zero (h_loc_8506 _) (exp_ne_zero _)) (h_loc_8506 0), hshift 0⟩
    have h_loc_10868 : R *ᵥ (((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q) =
        ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (scaled_frequency 2 p' ᵥ* R) +
        (2 * Real.pi * I) • scaled_frequency 2 p,
      -(Real.pi * I * (scaled_frequency 2 p' ⬝ᵥ τ' *ᵥ scaled_frequency 2 p')) -
        2 * Real.pi * I * (scaled_frequency 2 p' ⬝ᵥ b) +
        Real.pi * I * (scaled_frequency 2 p ⬝ᵥ τ *ᵥ scaled_frequency 2 p), fun z => ?_⟩
    have hz := hshift z
    rw [h_loc_10868, theta_coordinate_translation hQ lie_103 hτ'.1] at hz
    have aev_102 := smul_left_injective ℂ (hV g 2 τ' (R *ᵥ z + b) h2 h_loc_5346 hτ') hz
    have hlo_102 : κ (z + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ p q) =
        exp (theta_term_1 2 τ' p' (R *ᵥ z + b) - theta_term_1 2 τ p z) * κ z := by
      rw [exp_sub, aev_102]
      field_simp [h_loc_8506 z, exp_ne_zero]
    rw [hlo_102]
    congr 2
    simp only [theta_term_1, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, h_loc_3500⟩ := hE g 2 τ κ h2 hτ hdiff h_loc_8506 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, h_loc_3500 z]⟩

end w_arith.AbelianHeights_1
