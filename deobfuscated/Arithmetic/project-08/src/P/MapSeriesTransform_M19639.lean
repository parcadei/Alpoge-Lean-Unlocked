module
public import P.FgAdjoinAndIsTranscendenceBasis_M30930

@[expose] public section

namespace Corollaries_1

open PowerSeries

section h_arg_3759

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (h_arg_8747 : ℕ → R)

private noncomputable def recursive_series_approximation : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => recursive_series_approximation k + C (-(h_arg_8747 (k + 2) *
      coeff (k + 3) (power_series_transform s r₁ r₀ c (recursive_series_approximation k)))) * X ^ (k + 2)

private lemma approximation_succ_sub (k : ℕ) :
    recursive_series_approximation s r₁ r₀ c h_arg_8747 (k + 1) - recursive_series_approximation s r₁ r₀ c h_arg_8747 k =
      C (-(h_arg_8747 (k + 2) * coeff (k + 3) (power_series_transform s r₁ r₀ c (recursive_series_approximation s r₁ r₀ c h_arg_8747 k)))) *
        X ^ (k + 2) := by
  rw [recursive_series_approximation]; ring

private lemma recursive_approximation_difference {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ recursive_series_approximation s r₁ r₀ c h_arg_8747 l - recursive_series_approximation s r₁ r₀ c h_arg_8747 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l exists_compatible_local_transform ih =>
    have e : recursive_series_approximation s r₁ r₀ c h_arg_8747 (l + 1) - recursive_series_approximation s r₁ r₀ c h_arg_8747 k =
        (recursive_series_approximation s r₁ r₀ c h_arg_8747 (l + 1) - recursive_series_approximation s r₁ r₀ c h_arg_8747 l) +
          (recursive_series_approximation s r₁ r₀ c h_arg_8747 l - recursive_series_approximation s r₁ r₀ c h_arg_8747 k) := by ring
    rw [e, approximation_succ_sub]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma sq_dvd_series_approx_sub_x (k : ℕ) : X ^ 2 ∣ recursive_series_approximation s r₁ r₀ c h_arg_8747 k - X := by
  have := recursive_approximation_difference s r₁ r₀ c h_arg_8747 (Nat.zero_le k)
  simpa [recursive_series_approximation] using this

private lemma x_dvd_of_tangent_to_identity {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma initial_coeffs_of_square_dvd {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → ring_sequence_term s r₀ n * h_arg_8747 n = 1)
include hL

private lemma recursive_approx_transform_bound (k : ℕ) :
    X ^ (k + 3) ∣ power_series_transform s r₁ r₀ c (recursive_series_approximation s r₁ r₀ c h_arg_8747 k) := by
  induction k with
  | zero => simpa [recursive_series_approximation] using x_cube_dvd_transform s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := initial_coeffs_of_square_dvd (sq_dvd_series_approx_sub_x s r₁ r₀ c h_arg_8747 k)
    set A := recursive_series_approximation s r₁ r₀ c h_arg_8747 k
    set δ := -(h_arg_8747 (k + 2) * coeff (k + 3) (power_series_transform s r₁ r₀ c A))
    have hA : recursive_series_approximation s r₁ r₀ c h_arg_8747 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [recursive_series_approximation]
    have hd := series_transform_contraction s r₁ r₀ c
      (x_dvd_of_tangent_to_identity (sq_dvd_series_approx_sub_x s r₁ r₀ c h_arg_8747 (k + 1)))
      (x_dvd_of_tangent_to_identity (sq_dvd_series_approx_sub_x s r₁ r₀ c h_arg_8747 k)) (k + 2)
      (by rw [approximation_succ_sub]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have uniform_intermediate_valuation_condition_1 : m = k + 3 := by omega
      subst uniform_intermediate_valuation_condition_1
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        transform_coeff_perturbation s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (power_series_transform s r₁ r₀ c A))) * this


private noncomputable def auxiliary_power_series_1 : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (recursive_series_approximation s r₁ r₀ c h_arg_8747 n)

omit hL in
private lemma pow_dvd_series_sub_approximation (k : ℕ) :
    X ^ (k + 2) ∣ auxiliary_power_series_1 s r₁ r₀ c h_arg_8747 - recursive_series_approximation s r₁ r₀ c h_arg_8747 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, auxiliary_power_series_1, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := recursive_approximation_difference s r₁ r₀ c h_arg_8747 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := recursive_approximation_difference s r₁ r₀ c h_arg_8747 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma square_dvd_series_sub_x : X ^ 2 ∣ auxiliary_power_series_1 s r₁ r₀ c h_arg_8747 - X := by
  have h := dvd_add (pow_dvd_series_sub_approximation s r₁ r₀ c h_arg_8747 0) (sq_dvd_series_approx_sub_x s r₁ r₀ c h_arg_8747 0)
  simpa using h

private lemma transform_solution_eq_zero : power_series_transform s r₁ r₀ c (auxiliary_power_series_1 s r₁ r₀ c h_arg_8747) = 0 := by
  ext m
  have hd := series_transform_contraction s r₁ r₀ c (x_dvd_of_tangent_to_identity (square_dvd_series_sub_x s r₁ r₀ c h_arg_8747))
    (x_dvd_of_tangent_to_identity (sq_dvd_series_approx_sub_x s r₁ r₀ c h_arg_8747 m)) (m + 2) (pow_dvd_series_sub_approximation s r₁ r₀ c h_arg_8747 m)
  have ha := recursive_approx_transform_bound s r₁ r₀ c h_arg_8747 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma transform_solution_unique {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (h_loc_5319 : power_series_transform s r₁ r₀ c ψ = 0) (h_loc_15386 : power_series_transform s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := initial_coeffs_of_square_dvd hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have h_loc_8553 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := series_transform_contraction s r₁ r₀ c (x_dvd_of_tangent_to_identity hψ) (x_dvd_of_tangent_to_identity hφ') _ h_loc_8553
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, h_loc_5319, transform_coeff_perturbation s r₁ r₀ c h0 h1 (by omega) δ, h_loc_15386] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (h_arg_8747 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end h_arg_3759


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma derivative_map_series (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma map_series_transform (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (power_series_transform s r₁ r₀ c ψ) = power_series_transform (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [power_series_transform, map_mul, map_add, map_sub, map_pow, derivative_map_series, map_X, map_C,
    map_ofNat]

private lemma pow_dvd_map_series (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma derivative_const_mul_series {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma schwarzian_polynomial_identity (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * power_series_transform (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [derivative_const_mul_series, power_series_transform]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma recursive_coeff_vanish {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (recursive_series_approximation (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [recursive_series_approximation, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [recursive_series_approximation, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        transform_coeff_vanish (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma recurrence_factor_pos {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < ring_sequence_term s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold ring_sequence_term
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma recurrence_factor_ne_zero {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    ring_sequence_term (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (recurrence_factor_pos ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem formal_series_solution_property : integer_polynomial_bound_1 := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set h_loc_15848 : ℚ := 2 * (j₀ : ℚ) - 1968 with h_arg_2342
  set h_loc_1823 : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with h_arg_13880
  set q : ℕ → ℚ := fun n => (ring_sequence_term sq h_loc_1823 n)⁻¹ with hq
  have h_loc_4594 : ∀ n, ring_sequence_term (Polynomial.C sq) (Polynomial.C h_loc_1823) n =
      Polynomial.C (ring_sequence_term sq h_loc_1823 n) := by
    intro n
    simp only [ring_sequence_term, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → ring_sequence_term (Polynomial.C sq) (Polynomial.C h_loc_1823) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [h_loc_4594, ← map_mul, hq, mul_inv_cancel₀ (recurrence_factor_ne_zero hj hn), map_one]
  set S := auxiliary_power_series_1 (Polynomial.C sq) (Polynomial.C h_loc_15848) (Polynomial.C h_loc_1823) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, auxiliary_power_series_1, coeff_mk]
    exact recursive_coeff_vanish q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set h_loc_7732 := map f S with h_loc_10293
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ h_loc_7732 - X := by
      have := pow_dvd_map_series f (square_dvd_series_sub_x (Polynomial.C sq) (Polynomial.C h_loc_15848)
        (Polynomial.C h_loc_1823) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set extend_matrix_subspace : K := 2 * (j₀ : K) - 1728 with hsK
    set h_loc_2790 : K := 2 * (j₀ : K) - 1968 with h_loc_23268
    set h_loc_18628 : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with h_arg_8104
    have finite_place_sum_of_projective_image : f (Polynomial.C sq) = extend_matrix_subspace := by rw [hfC]; push_cast [hsq, hsK]; ring
    have h_loc_18669 : f (Polynomial.C h_loc_15848) = h_loc_2790 := by rw [hfC]; push_cast [h_arg_2342, h_loc_23268]; ring
    have h_loc_16750 : f (Polynomial.C h_loc_1823) = h_loc_18628 := by rw [hfC]; push_cast [h_arg_13880, h_arg_8104]; ring
    have h_loc_10744 : power_series_transform extend_matrix_subspace h_loc_2790 h_loc_18628 u h_loc_7732 = 0 := by
      have := congrArg (map f) (transform_solution_eq_zero (Polynomial.C sq) (Polynomial.C h_loc_15848)
        (Polynomial.C h_loc_1823) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [map_series_transform, map_zero, finite_place_sum_of_projective_image, h_loc_18669, h_loc_16750, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → ring_sequence_term extend_matrix_subspace h_loc_18628 n * (q n : K) = 1 := by
      intro n hn
      have e : ring_sequence_term extend_matrix_subspace h_loc_18628 n = ((ring_sequence_term sq h_loc_1823 n : ℚ) : K) := by
        rw [← finite_place_sum_of_projective_image, ← h_loc_16750, hfC, hfC]; simp [ring_sequence_term]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (recurrence_factor_ne_zero hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : power_series_transform extend_matrix_subspace h_loc_2790 h_loc_18628 u ψ = 0) =>
      transform_solution_unique extend_matrix_subspace h_loc_2790 h_loc_18628 u (fun n => (q n : K)) hLK h1 hKsub h2 h_loc_10744
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * h_loc_7732) := by
      intro n; simp [coeff_C_mul, h_loc_10293, coeff_map, hf]
    simp only [hcoeff]
    have submodule_geometry_eq : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have h_loc_20176 : power_series_transform extend_matrix_subspace h_loc_2790 h_loc_18628 u ψ = 0 := by
        have e := schwarzian_polynomial_identity K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left submodule_geometry_eq
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub h_loc_20176]
      intro n; rfl
    · intro h
      have hφ : φ = C u * h_loc_7732 := by ext n; exact h n
      obtain ⟨h0, h1⟩ := initial_coeffs_of_square_dvd hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := schwarzian_polynomial_identity K hj u h_loc_7732 x y φ hφ hx hy
      rw [h_loc_10744, mul_zero] at e
      exact sub_eq_zero.1 e

end Corollaries_1
