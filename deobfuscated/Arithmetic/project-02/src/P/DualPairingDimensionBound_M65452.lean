import P.ModelLiftingPrinciples_M83199

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.absolute_value_comparison_4.PrimeFields

variable {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

theorem exists_rational_derivation_eigenvalue (Z : Fin 3 → A) (int_109 : Z ≠ 0) :
    ∃ g : A, g ≠ 0 ∧ ∃ Y : Fin 3 → A, (∀ p : A, Prime p → ∃ j, ¬ p ∣ Y j) ∧ ∀ j, Z j = g * Y j := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid A
  set g := gcd (Z 0) (gcd (Z 1) (Z 2)) with hg
  have hdvd : ∀ j, ∃ c, Z j = g * c := by
    intro j
    fin_cases j
    · exact gcd_dvd_left _ _
    · exact (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
    · exact (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  have hg0 : g ≠ 0 := by
    intro h0
    apply int_109
    funext j
    obtain ⟨c, hc⟩ := hdvd j
    rw [hc, h0, zero_mul, Pi.zero_apply]
  choose Y hY using hdvd
  refine ⟨g, hg0, Y, fun p hp => ?_, hY⟩
  by_contra h
  push Not at h
  have hpg : ∀ j, p * g ∣ Z j := fun j => by
    rw [hY j, mul_comm g]
    exact mul_dvd_mul_right (h j) g
  obtain ⟨k, hk⟩ : p * g ∣ g := dvd_gcd (hpg 0) (dvd_gcd (hpg 1) (hpg 2))
  have h1 : g * (p * k) = g * 1 := by
    rw [mul_one]
    conv_rhs => rw [hk]
    ring
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨k, (mul_left_cancel₀ hg0 h1).symm⟩)

private lemma dvd_of_dvd_mul_coordinate_powers {Y : Fin 3 → A} (hY : ∀ p : A, Prime p → ∃ j, ¬ p ∣ Y j)
    (h_mem_1528 : Y ≠ 0) (n : Fin 3 → ℕ) (b : A) : ∀ a : A, (∀ j, b ∣ a * Y j ^ n j) → b ∣ a := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro a h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h_mem_1528 (funext hc)
    rcases mul_eq_zero.mp (zero_dvd_iff.mp (h j)) with h' | h'
    · rw [h']
    · exact absurd (pow_eq_zero_iff'.mp h').1 hj
  | h₂ x hx =>
    intro a _
    exact hx.dvd
  | h₃ b p _ hp ih =>
    intro a h
    obtain ⟨j, hj⟩ := hY p hp
    have hpa : p ∣ a := by
      rcases hp.dvd_or_dvd ((dvd_mul_right p b).trans (h j)) with h' | h'
      · exact h'
      · exact absurd (hp.dvd_of_dvd_pow h') hj
    obtain ⟨a', rfl⟩ := hpa
    have hb : b ∣ a' := ih a' fun k => by
      have hk := h k
      rw [mul_assoc] at hk
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hk
    exact mul_dvd_mul_left p hb

theorem dual_pairing_dimension_bound {K : Type} [Field K] (ι : A →+* K) (hι : Function.Injective ι) {Y : Fin 3 → A}
    (hY : ∀ p : A, Prime p → ∃ j, ¬ p ∣ Y j) (h_mem_1528 : Y ≠ 0) {z : K}
    (h : ∀ j, ∃ (n : ℕ) (a : A), z * ι (Y j) ^ n = ι a) : z ∈ ι.range := by
  obtain ⟨j₀, degree_budget⟩ : ∃ j, Y j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h_mem_1528 (funext hc)
  choose n a ha using h
  have key : ∀ j, Y j₀ ^ n j₀ ∣ a j₀ * Y j ^ n j := fun j => ⟨a j, hι (by
    simp only [map_mul, map_pow]
    rw [← ha j₀, ← ha j]
    ring)⟩
  obtain ⟨q, hq⟩ := dvd_of_dvd_mul_coordinate_powers hY h_mem_1528 n _ _ key
  refine ⟨q, ?_⟩
  have eva_108 : ι (Y j₀) ^ n j₀ ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff ι hι).mpr degree_budget)
  apply mul_right_cancel₀ eva_108
  rw [ha j₀, hq, map_mul, map_pow]
  ring

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.absolute_value_comparison_4.PrimeFields
