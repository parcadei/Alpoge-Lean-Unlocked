module
public import P.Core_M10924

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

private def auxiliary_ring_expression_1 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w : R) : R :=
  (2 * Y₁ * Z₃ - 3 * Z₂ ^ 2) * (x + c) ^ 2 * (w ^ 2 * (x * w + c) ^ 2) +
    Y₁ ^ 4 * ((j + x * w) ^ 2 - 1968 * (j + x * w) + 2654208) * (x + c) ^ 2 -
    Y₁ ^ 2 * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) * (w ^ 2 * (x * w + c) ^ 2)

private def auxiliary_ring_expression_2 {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w e p G H δ : R) : R :=
  (2 * (p * (Z₃ + e * H) + Y₁ * H) - 3 * G * (2 * Z₂ + e * G)) * (x + c) ^ 2 *
      ((w + e * δ) ^ 2 * (x * (w + e * δ) + c) ^ 2) +
    (2 * Y₁ * Z₃ - 3 * Z₂ ^ 2) * (x + c) ^ 2 *
      (δ * (w + e * δ + w) * (x * (w + e * δ) + c) ^ 2 +
        w ^ 2 * (x * δ * (x * (w + e * δ) + c + x * w + c))) +
    p * ((Y₁ + e * p) ^ 3 + (Y₁ + e * p) ^ 2 * Y₁ + (Y₁ + e * p) * Y₁ ^ 2 + Y₁ ^ 3) *
      ((j + x * (w + e * δ)) ^ 2 - 1968 * (j + x * (w + e * δ)) + 2654208) * (x + c) ^ 2 +
    Y₁ ^ 4 * (x * δ * (x * (w + e * δ) + x * w + 2 * j - 1968)) * (x + c) ^ 2 -
    (p * (Y₁ + e * p + Y₁) * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) *
        ((w + e * δ) ^ 2 * (x * (w + e * δ) + c) ^ 2) +
      Y₁ ^ 2 * ((j + x) ^ 2 - 1968 * (j + x) + 2654208) *
        (δ * (w + e * δ + w) * (x * (w + e * δ) + c) ^ 2 +
          w ^ 2 * (x * δ * (x * (w + e * δ) + c + x * w + c))))

private lemma polynomial_increment_factorization {R : Type*} [CommRing R] (x c j Y₁ Z₂ Z₃ w e p G H δ : R) :
    auxiliary_ring_expression_1 x c j (Y₁ + e * p) (Z₂ + e * G) (Z₃ + e * H) (w + e * δ) -
        auxiliary_ring_expression_1 x c j Y₁ Z₂ Z₃ w = e * auxiliary_ring_expression_2 x c j Y₁ Z₂ Z₃ w e p G H δ := by
  unfold auxiliary_ring_expression_1 auxiliary_ring_expression_2
  ring

private lemma polynomial_first_variation {R : Type*} [CommRing R] (c j Y₁ w p G H δ : R) :
    auxiliary_ring_expression_2 0 c j Y₁ 0 0 w 0 p G H δ =
      2 * Y₁ * H * c ^ 2 * (w ^ 2 * c ^ 2) + 4 * p * Y₁ ^ 3 * (j ^ 2 - 1968 * j + 2654208) * c ^ 2 -
        (2 * p * Y₁ * (j ^ 2 - 1968 * j + 2654208) * (w ^ 2 * c ^ 2) +
          Y₁ ^ 2 * (j ^ 2 - 1968 * j + 2654208) * (2 * δ * w * c ^ 2)) := by
  unfold auxiliary_ring_expression_2
  ring

private lemma map_polynomial_increment {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x c j Y₁ Z₂ Z₃ w e p G H δ : R) :
    f (auxiliary_ring_expression_2 x c j Y₁ Z₂ Z₃ w e p G H δ) =
      auxiliary_ring_expression_2 (f x) (f c) (f j) (f Y₁) (f Z₂) (f Z₃) (f w) (f e) (f p) (f G) (f H)
        (f δ) := by
  simp only [auxiliary_ring_expression_2, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma derivative_succ_pow_mul (n : ℕ) (g : ℂ⟦X⟧) :
    derivative (X ^ (n + 1) * g) = X ^ n * ((n + 1 : ℂ⟦X⟧) * g + X * derivative g) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private lemma euler_derivative_monomial_mul (n : ℕ) (g : ℂ⟦X⟧) :
    X * derivative (X ^ n * g) = X ^ n * ((n : ℂ⟦X⟧) * g + X * derivative g) := by
  rcases n with _ | n
  · simp
  · rw [derivative_succ_pow_mul]
    push_cast
    ring

private lemma series_derivative_relation {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {u : ℂ} {φ w : ℂ⟦X⟧}
    (hφ : matrix_orbit_condition (j₀ : ℂ) u φ) (hw : φ = X * w) :
    auxiliary_ring_expression_1 X (C (2 * (j₀ : ℂ) - 1728)) (C (j₀ : ℂ)) (derivative φ)
      (X * derivative (derivative φ)) (X ^ 2 * derivative (derivative (derivative φ))) w = 0 := by
  obtain ⟨-, -, h⟩ := hφ
  have h' := h _ _ rfl rfl
  have hX : (X : ℂ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  refine (mul_eq_zero.mp ?_).resolve_left hX
  unfold auxiliary_ring_expression_1
  rcases hj with rfl | rfl
  · simp only [Int.cast_zero, mul_zero, zero_sub, map_zero, zero_add, map_neg, map_ofNat] at h' ⊢
    rw [hw] at h' ⊢
    linear_combination h'
  · simp only [Int.cast_ofNat, map_sub, map_mul, map_ofNat] at h' ⊢
    rw [hw] at h' ⊢
    linear_combination h'

theorem matrix_orbit_unique {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {u : ℂ} (hu : u ≠ 0) {φ ψ : ℂ⟦X⟧}
    (h₁ : matrix_orbit_condition (j₀ : ℂ) u φ) (h₂ : matrix_orbit_condition (j₀ : ℂ) u ψ) : φ = ψ := by
  by_contra eva_108
  have hex : ∃ n, coeff n φ ≠ coeff n ψ := by
    by_contra h
    exact eva_108 (ext fun n ↦ not_not.mp fun hn ↦ h ⟨n, hn⟩)
  classical
  obtain ⟨n, hn, stable_subspace_of_commuting_span⟩ : ∃ n, coeff n φ ≠ coeff n ψ ∧ ∀ m < n, coeff m φ = coeff m ψ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ not_not.mp (Nat.find_min hex hm)⟩
  obtain ⟨δ, hδ⟩ : X ^ n ∣ φ - ψ :=
    X_pow_dvd_iff.mpr fun m hm ↦ by rw [map_sub, stable_subspace_of_commuting_span m hm, sub_self]
  have prime_bound_le : constantCoeff δ ≠ 0 := by
    intro h0
    apply hn
    have := congrArg (coeff n) hδ
    simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, h0, map_sub, sub_eq_zero] at this
    exact this
  have h_loc_13208 : constantCoeff φ = 0 := h₁.1
  have h_loc_2294 : coeff 1 φ = u := h₁.2.1
  have h_loc_17848 : constantCoeff ψ = 0 := h₂.1
  have h_loc_23699 : coeff 1 ψ = u := h₂.2.1
  have hn2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · exact hn (by
        rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h_loc_13208, h_loc_17848])
    · exact hn (h_loc_2294.trans h_loc_23699.symm)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, wed_100⟩ : X ∣ ψ := X_dvd_iff.mpr h_loc_17848
  have height_cons_one_le_sum : constantCoeff v = u := by
    rw [← h_loc_23699, wed_100, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  set e : ℂ⟦X⟧ := X ^ (k + 1) with he
  have hφ : φ = ψ + X ^ (k + 2) * δ := by rw [← hδ]; ring
  have hw : φ = X * (v + e * δ) := by rw [hφ, wed_100, he]; ring
  set p : ℂ⟦X⟧ := ((k + 1 : ℕ) + 1 : ℂ⟦X⟧) * δ + X * derivative δ with hp
  have hf1 : derivative (X ^ (k + 2) * δ) = e * p := by
    rw [derivative_succ_pow_mul, he, hp]
  set G : ℂ⟦X⟧ := ((k : ℕ) + 1 : ℂ⟦X⟧) * p + X * derivative p with hG
  have hf2 : derivative (derivative (X ^ (k + 2) * δ)) = X ^ k * G := by
    rw [hf1, he, derivative_succ_pow_mul]
  set H : ℂ⟦X⟧ := ((k : ℕ) : ℂ⟦X⟧) * G + X * derivative G with hH
  have h_loc_17662 : X * derivative (derivative (derivative (X ^ (k + 2) * δ))) = X ^ k * H := by
    rw [hf2, euler_derivative_monomial_mul]
  have hY : derivative φ = derivative ψ + e * p := by rw [hφ, map_add, hf1]
  have h_loc_9389 : X * derivative (derivative φ) = X * derivative (derivative ψ) + e * G := by
    rw [hφ, map_add, map_add, mul_add, hf2, he]; ring
  have h_ne_219 : X ^ 2 * derivative (derivative (derivative φ)) =
      X ^ 2 * derivative (derivative (derivative ψ)) + e * H := by
    have : X ^ 2 * derivative (derivative (derivative (X ^ (k + 2) * δ))) = e * H := by
      rw [pow_two, mul_assoc, h_loc_17662, he]; ring
    rw [hφ, map_add, map_add, map_add, mul_add, this]
  have h_loc_15811 := series_derivative_relation hj h₁ hw
  have h_loc_23260 := series_derivative_relation hj h₂ wed_100
  rw [h_ne_219, h_loc_9389, hY] at h_loc_15811
  have hdiff := polynomial_increment_factorization X (C (2 * (j₀ : ℂ) - 1728)) (C (j₀ : ℂ)) (derivative ψ)
    (X * derivative (derivative ψ)) (X ^ 2 * derivative (derivative (derivative ψ))) v e p G H δ
  rw [h_loc_15811, h_loc_23260, sub_zero, eq_comm, mul_eq_zero] at hdiff
  have he0 : e ≠ 0 := pow_ne_zero _ X_ne_zero
  have hQ := congrArg constantCoeff (hdiff.resolve_left he0)
  rw [map_polynomial_increment, map_zero] at hQ
  have c1 : constantCoeff (derivative ψ) = u := by
    rw [wed_100, Derivation.leibniz, derivative_X]
    simp [height_cons_one_le_sum]
  have c2 : constantCoeff e = 0 := by simp [he]
  have cp : constantCoeff p = ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hp, map_add, map_mul, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero]
    push_cast
    ring
  have cG : constantCoeff G = ((k : ℂ) + 1) * ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hG, map_add, map_mul, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero,
      cp]
    ring
  have cH : constantCoeff H = (k : ℂ) * ((k : ℂ) + 1) * ((k : ℂ) + 2) * constantCoeff δ := by
    simp only [hH, map_add, map_mul, map_natCast, constantCoeff_X, zero_mul, add_zero, cG]
    ring
  simp only [constantCoeff_X, constantCoeff_C, map_mul, map_pow, zero_mul, c1, c2, cp, cH,
    height_cons_one_le_sum, zero_pow two_ne_zero] at hQ
  rw [polynomial_first_variation] at hQ
  have val_151 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rcases hj with rfl | rfl
  · have h32 : (3 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 2 ≠ 0)
    have neg_three_quarters_lt_im : (3 * (k : ℂ) + 4) ≠ 0 := by exact_mod_cast (by omega : 3 * k + 4 ≠ 0)
    push_cast at hQ
    have : u ^ 3 * constantCoeff δ * ((k : ℂ) + 1) * (3 * (k : ℂ) + 2) * (3 * (k : ℂ) + 4) = 0 := by
      linear_combination hQ / (2 * 2985984 * 331776)
    simp [hu, prime_bound_le, val_151, h32, neg_three_quarters_lt_im] at this
  · have h21 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have h23 : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
    push_cast at hQ
    have : u ^ 3 * constantCoeff δ * ((k : ℂ) + 1) * (2 * (k : ℂ) + 1) * (2 * (k : ℂ) + 3) = 0 := by
      linear_combination hQ / (2 * 2985984 * 746496)
    simp [hu, prime_bound_le, val_151, h21, h23] at this

end Corollaries_1
