module
public import P.IntegerPolynomialBound_M99431

@[expose] public section

namespace Corollaries_1

open PowerSeries

variable {R : Type*} [CommRing R]

noncomputable def power_series_transform (s r₁ r₀ c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) * (X ^ 2 * (X + C s) ^ 2) *
      (ψ ^ 2 * (C c * ψ + C s) ^ 2) +
    d⁄dX ψ ^ 4 * ((C c * ψ) ^ 2 + C r₁ * (C c * ψ) + C r₀) * (X ^ 2 * (X + C s) ^ 2) -
    d⁄dX ψ ^ 2 * (X ^ 2 + C r₁ * X + C r₀) * (ψ ^ 2 * (C c * ψ + C s) ^ 2)

def ring_sequence_term (s r₀ : R) (n : ℕ) : R :=
  2 * s ^ 2 * ((n : R) - 1) * ((n : R) * ((n : R) - 2) * s ^ 2 + r₀)

private lemma pow_pred_dvd_derivative {f : R⟦X⟧} {m : ℕ} (h : X ^ m ∣ f) :
    X ^ (m - 1) ∣ d⁄dX f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [coeff_derivative, h (i + 1) (by omega), zero_mul]

private lemma variable_pow_dvd_of_support {f : R⟦X⟧} {a b : ℕ} (hab : a ≤ b) (h : X ^ b ∣ f) :
    X ^ a ∣ f :=
  (pow_dvd_pow X hab).trans h

private lemma dvd_mul_sub_mul_1 {p x₁ x₂ y₁ y₂ : R⟦X⟧} (h₁ : p ∣ (x₁ - x₂) * y₁)
    (h₂ : p ∣ x₂ * (y₁ - y₂)) : p ∣ x₁ * y₁ - x₂ * y₂ := by
  have e : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
  rw [e]
  exact dvd_add h₁ h₂

private lemma x_pow_dvd_mul {f g : R⟦X⟧} {a b k : ℕ} (hk : k ≤ a + b) (hf : X ^ a ∣ f)
    (hg : X ^ b ∣ g) : X ^ k ∣ f * g :=
  variable_pow_dvd_of_support hk (by rw [pow_add]; exact mul_dvd_mul hf hg)

private lemma dvd_triple_product_sub {p a₁ a₂ b c₁ c₂ : R⟦X⟧} (h₁ : p ∣ (a₁ - a₂) * (b * c₁))
    (h₂ : p ∣ (a₂ * b) * (c₁ - c₂)) : p ∣ a₁ * b * c₁ - a₂ * b * c₂ := by
  have e : a₁ * b * c₁ - a₂ * b * c₂ = (a₁ - a₂) * (b * c₁) + (a₂ * b) * (c₁ - c₂) := by ring
  rw [e]
  exact dvd_add h₁ h₂

private lemma false_assignment_eq_none_assignment {p a₁ a₂ b₁ b₂ c : R⟦X⟧} (h₁ : p ∣ (a₁ - a₂) * (b₁ * c))
    (h₂ : p ∣ a₂ * ((b₁ - b₂) * c)) : p ∣ a₁ * b₁ * c - a₂ * b₂ * c := by
  have e : a₁ * b₁ * c - a₂ * b₂ * c = (a₁ - a₂) * (b₁ * c) + a₂ * ((b₁ - b₂) * c) := by ring
  rw [e]
  exact dvd_add h₁ h₂

private noncomputable def series_scaling_term (s c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) * (X ^ 2 * (X + C s) ^ 2) *
    (ψ ^ 2 * (C c * ψ + C s) ^ 2)

private noncomputable def series_linear_transform (s r₁ r₀ c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  d⁄dX ψ ^ 4 * ((C c * ψ) ^ 2 + C r₁ * (C c * ψ) + C r₀) * (X ^ 2 * (X + C s) ^ 2)

private noncomputable def series_auxiliary_transform (s r₁ r₀ c : R) (ψ : R⟦X⟧) : R⟦X⟧ :=
  d⁄dX ψ ^ 2 * (X ^ 2 + C r₁ * X + C r₀) * (ψ ^ 2 * (C c * ψ + C s) ^ 2)

private lemma series_transform_decomposition (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    power_series_transform s r₁ r₀ c ψ = series_scaling_term s c ψ + series_linear_transform s r₁ r₀ c ψ -
      series_auxiliary_transform s r₁ r₀ c ψ := rfl

theorem series_transform_contraction (s r₁ r₀ c : R) {ψ₁ ψ₂ : R⟦X⟧} (h₁ : X ∣ ψ₁) (h₂ : X ∣ ψ₂) (m : ℕ)
    (h : X ^ m ∣ ψ₁ - ψ₂) :
    X ^ (m + 1) ∣ power_series_transform s r₁ r₀ c ψ₁ - power_series_transform s r₁ r₀ c ψ₂ := by
  have e1 : X ^ (m - 1) ∣ d⁄dX ψ₁ - d⁄dX ψ₂ := by
    rw [← map_sub]; exact pow_pred_dvd_derivative h
  have e2 : X ^ (m - 1 - 1) ∣ d⁄dX (d⁄dX ψ₁) - d⁄dX (d⁄dX ψ₂) := by
    rw [← map_sub]; exact pow_pred_dvd_derivative e1
  have spe_100 : X ^ (m - 1 - 1 - 1) ∣ d⁄dX (d⁄dX (d⁄dX ψ₁)) - d⁄dX (d⁄dX (d⁄dX ψ₂)) := by
    rw [← map_sub]; exact pow_pred_dvd_derivative e2
  have sq₁ : X ^ 2 ∣ ψ₁ ^ 2 := pow_dvd_pow_of_dvd h₁ 2
  have sq₂ : X ^ 2 ∣ ψ₂ ^ 2 := pow_dvd_pow_of_dvd h₂ 2
  have hB : X ^ 2 ∣ X ^ 2 * (X + C s) ^ 2 := dvd_mul_right _ _
  have q : X ^ (m + 1) ∣ ψ₁ ^ 2 - ψ₂ ^ 2 := by
    have e : ψ₁ ^ 2 - ψ₂ ^ 2 = (ψ₁ - ψ₂) * (ψ₁ + ψ₂) := by ring
    rw [e, pow_succ]
    exact mul_dvd_mul h (dvd_add h₁ h₂)
  have lin : X ^ m ∣ C c * ψ₁ - C c * ψ₂ := by
    rw [← mul_sub]; exact h.mul_left _
  have adjoint_intertwining_2 : X ^ m ∣ (C c * ψ₁ + C s) ^ 2 - (C c * ψ₂ + C s) ^ 2 := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ 2)
    rw [add_sub_add_right_eq_sub]; exact lin
  have hC : X ^ (m + 1) ∣ ψ₁ ^ 2 * (C c * ψ₁ + C s) ^ 2 - ψ₂ ^ 2 * (C c * ψ₂ + C s) ^ 2 :=
    dvd_mul_sub_mul_1 (q.mul_right _) (x_pow_dvd_mul (by omega) sq₂ adjoint_intertwining_2)
  have t1 : X ^ (m + 1) ∣ series_scaling_term s c ψ₁ - series_scaling_term s c ψ₂ := by
    unfold series_scaling_term
    have hA : X ^ (m - 1 - 1 - 1) ∣
        (2 * d⁄dX ψ₁ * d⁄dX (d⁄dX (d⁄dX ψ₁)) - 3 * d⁄dX (d⁄dX ψ₁) ^ 2) -
          (2 * d⁄dX ψ₂ * d⁄dX (d⁄dX (d⁄dX ψ₂)) - 3 * d⁄dX (d⁄dX ψ₂) ^ 2) := by
      have e : (2 * d⁄dX ψ₁ * d⁄dX (d⁄dX (d⁄dX ψ₁)) - 3 * d⁄dX (d⁄dX ψ₁) ^ 2) -
          (2 * d⁄dX ψ₂ * d⁄dX (d⁄dX (d⁄dX ψ₂)) - 3 * d⁄dX (d⁄dX ψ₂) ^ 2) =
          2 * (d⁄dX ψ₁ * d⁄dX (d⁄dX (d⁄dX ψ₁)) - d⁄dX ψ₂ * d⁄dX (d⁄dX (d⁄dX ψ₂))) -
            3 * (d⁄dX (d⁄dX ψ₁) ^ 2 - d⁄dX (d⁄dX ψ₂) ^ 2) := by ring
      rw [e]
      refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
      · exact dvd_mul_sub_mul_1 ((variable_pow_dvd_of_support (by omega) e1).mul_right _) (spe_100.mul_left _)
      · exact (variable_pow_dvd_of_support (by omega) e2).trans (sub_dvd_pow_sub_pow _ _ 2)
    exact dvd_triple_product_sub (x_pow_dvd_mul (by omega) hA
      (x_pow_dvd_mul (le_refl 4) hB (dvd_mul_of_dvd_left sq₁ _))) (dvd_mul_of_dvd_right hC _)
  have t2 : X ^ (m + 1) ∣ series_linear_transform s r₁ r₀ c ψ₁ - series_linear_transform s r₁ r₀ c ψ₂ := by
    unfold series_linear_transform
    have hS : X ^ m ∣ ((C c * ψ₁) ^ 2 + C r₁ * (C c * ψ₁) + C r₀) -
        ((C c * ψ₂) ^ 2 + C r₁ * (C c * ψ₂) + C r₀) := by
      have e : ((C c * ψ₁) ^ 2 + C r₁ * (C c * ψ₁) + C r₀) -
          ((C c * ψ₂) ^ 2 + C r₁ * (C c * ψ₂) + C r₀) =
          ((C c * ψ₁) ^ 2 - (C c * ψ₂) ^ 2) + C r₁ * (C c * ψ₁ - C c * ψ₂) := by ring
      rw [e]
      exact dvd_add (lin.trans (sub_dvd_pow_sub_pow _ _ 2)) (lin.mul_left _)
    exact false_assignment_eq_none_assignment (x_pow_dvd_mul (by omega) (e1.trans (sub_dvd_pow_sub_pow _ _ 4))
      (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right (x_pow_dvd_mul (by omega) hS hB) _)
  have matrix_submodule_bound_combined : X ^ (m + 1) ∣ series_auxiliary_transform s r₁ r₀ c ψ₁ - series_auxiliary_transform s r₁ r₀ c ψ₂ := by
    unfold series_auxiliary_transform
    exact dvd_triple_product_sub (x_pow_dvd_mul (by omega) (e1.trans (sub_dvd_pow_sub_pow _ _ 2))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left sq₁ _) _)) (dvd_mul_of_dvd_right hC _)
  rw [series_transform_decomposition, series_transform_decomposition]
  have e : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : R⟦X⟧,
      a₁ + b₁ - c₁ - (a₂ + b₂ - c₂) = (a₁ - a₂) + (b₁ - b₂) - (c₁ - c₂) := by intros; ring
  rw [e]
  exact dvd_sub (dvd_add t1 t2) matrix_submodule_bound_combined


private def auxiliary_differential_expression {S : Type*} [CommRing S] (s r₁ r₀ c x ω d₁ d₂ d₃ : S) : S :=
  (2 * d₁ * d₃ - 3 * d₂ ^ 2) * (x ^ 2 * (x + s) ^ 2) * (ω ^ 2 * (c * ω + s) ^ 2) +
    d₁ ^ 4 * ((c * ω) ^ 2 + r₁ * (c * ω) + r₀) * (x ^ 2 * (x + s) ^ 2) -
    d₁ ^ 2 * (x ^ 2 + r₁ * x + r₀) * (ω ^ 2 * (c * ω + s) ^ 2)

private def auxiliary_ring_expression {S : Type*} [CommRing S] (s r₁ r₀ c x t w e p b₂ b₃ e₁ e₂ e₃ : S) :
    S :=
  (2 * (x ^ 2 * e₁ * b₃ + (p + t * e₁) * e₃) - 3 * e₂ * (2 * x * b₂ + t * e₂)) *
      ((x + s) ^ 2 * (w + t * e) ^ 2 * (c * x * (w + t * e) + s) ^ 2) +
    x ^ 2 * (2 * p * b₃ - 3 * b₂ ^ 2) * (x + s) ^ 2 * e * (c * x * (w + t * e + w) + s) *
      ((w + t * e) * (c * x * (w + t * e) + s) + w * (c * x * w + s)) +
    (x + s) ^ 2 * (e₁ * ((p + t * e₁) ^ 3 + (p + t * e₁) ^ 2 * p + (p + t * e₁) * p ^ 2 +
      p ^ 3) * ((c * (x * (w + t * e))) ^ 2 + r₁ * (c * (x * (w + t * e))) + r₀) +
      p ^ 4 * c * x * e * (c * x * (w + t * e + w) + r₁)) -
    (x ^ 2 + r₁ * x + r₀) *
      (e₁ * (p + t * e₁ + p) * ((w + t * e) * (c * x * (w + t * e) + s)) ^ 2 +
        p ^ 2 * e * (c * x * (w + t * e + w) + s) *
          ((w + t * e) * (c * x * (w + t * e) + s) + w * (c * x * w + s)))

private theorem ring_transform_difference {S : Type*} [CommRing S]
    (s r₁ r₀ c x t w e p b₂ b₃ e₁ e₂ e₃ D₂ D₃ : S)
    (h₂ : x ^ 2 * D₂ = x ^ 2 * b₂ + x * t * e₂) (h₃ : x ^ 3 * D₃ = x ^ 3 * b₃ + x * t * e₃) :
    auxiliary_differential_expression s r₁ r₀ c x (x * (w + t * e)) (p + t * e₁) D₂ D₃ -
        auxiliary_differential_expression s r₁ r₀ c x (x * w) p b₂ b₃ =
      x ^ 2 * t * auxiliary_ring_expression s r₁ r₀ c x t w e p b₂ b₃ e₁ e₂ e₃ := by
  unfold auxiliary_differential_expression auxiliary_ring_expression
  linear_combination
    (2 * (p + t * e₁) * x *
      ((x + s) ^ 2 * (w + t * e) ^ 2 * (c * x * (w + t * e) + s) ^ 2)) * h₃ +
    (-3 * (x ^ 2 * D₂ + x ^ 2 * b₂ + x * t * e₂) *
      ((x + s) ^ 2 * (w + t * e) ^ 2 * (c * x * (w + t * e) + s) ^ 2)) * h₂

variable {R : Type*} [CommRing R]

private theorem x_mul_derivative_x_pow_mul (k : ℕ) (g : R⟦X⟧) :
    X * derivative (X ^ k * g) = X ^ k * ((k : R⟦X⟧) * g + X * derivative g) := by
  rcases k with _ | k
  · simp
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
      nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

private theorem derivative_pow_succ_mul (m : ℕ) (e : R⟦X⟧) :
    derivative (X ^ (m + 1) * e) = X ^ m * (((m : R⟦X⟧) + 1) * e + X * derivative e) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem derivative_X_mul (g : R⟦X⟧) : derivative (X * g) = g + X * derivative g := by
  simp only [Derivation.leibniz, derivative_X, smul_eq_mul]
  ring

private theorem perturbation_constant_coeff (s r₁ r₀ c : R) (w e : R⟦X⟧) (m : ℕ) (hm : m ≠ 0) :
    ∃ Q : R⟦X⟧, power_series_transform s r₁ r₀ c (X * w + X ^ (m + 1) * e) - power_series_transform s r₁ r₀ c (X * w) =
        X ^ (m + 2) * Q ∧
      constantCoeff Q = ring_sequence_term s r₀ (m + 1) * constantCoeff w ^ 3 * constantCoeff e := by
  obtain ⟨p, hp⟩ : ∃ q : R⟦X⟧, q = derivative (X * w) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ q : R⟦X⟧, q = ((m : R⟦X⟧) + 1) * e + X * derivative e := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ q : R⟦X⟧, q = (m : R⟦X⟧) * e₁ + X * derivative e₁ := ⟨_, rfl⟩
  obtain ⟨e₃, h_le_5059⟩ : ∃ q : R⟦X⟧, q = (m : R⟦X⟧) * e₂ + X * derivative e₂ - e₂ := ⟨_, rfl⟩
  have hd₁ : derivative (X * w + X ^ (m + 1) * e) = p + X ^ m * e₁ := by
    rw [map_add, derivative_pow_succ_mul, hp, he₁]
  have hd₂ : X ^ 2 * derivative (p + X ^ m * e₁) = X ^ 2 * derivative p + X * X ^ m * e₂ := by
    rw [map_add, he₂]
    linear_combination X * x_mul_derivative_x_pow_mul m e₁
  have hd₃ : X ^ 3 * derivative (derivative (p + X ^ m * e₁)) =
      X ^ 3 * derivative (derivative p) + X * X ^ m * e₃ := by
    have hg := x_mul_derivative_x_pow_mul m e₁
    have h₁ := derivative_X_mul (derivative (X ^ m * e₁))
    have h₂ := x_mul_derivative_x_pow_mul m e₂
    rw [← he₂] at hg
    rw [hg] at h₁
    rw [map_add, map_add]
    linear_combination (-X ^ 2) * h₁ + X * h₂ - X * hg + (-X * X ^ m) * h_le_5059
  refine ⟨auxiliary_ring_expression (C s) (C r₁) (C r₀) (C c) X (X ^ m) w e p (derivative p)
    (derivative (derivative p)) e₁ e₂ e₃, ?_, ?_⟩
  · have key := ring_transform_difference (C s) (C r₁) (C r₀) (C c) X (X ^ m) w e p (derivative p)
      (derivative (derivative p)) e₁ e₂ e₃ _ _ hd₂ hd₃
    have hφ : X * w + X ^ (m + 1) * e = X * (w + X ^ m * e) := by ring
    have h_loc_20176 : ∀ ψ : R⟦X⟧, power_series_transform s r₁ r₀ c ψ = auxiliary_differential_expression (C s) (C r₁) (C r₀) (C c) X ψ
        (derivative ψ) (derivative (derivative ψ)) (derivative (derivative (derivative ψ))) :=
      fun ψ => by unfold power_series_transform auxiliary_differential_expression; ring
    rw [h_loc_20176, h_loc_20176, hd₁, hφ, ← hp]
    linear_combination key
  · have hX : constantCoeff (X ^ m : R⟦X⟧) = 0 := by
      rw [map_pow, constantCoeff_X, zero_pow hm]
    have hp0 : constantCoeff p = constantCoeff w := by
      rw [hp, derivative_X_mul]; simp
    have h₁ : constantCoeff e₁ = ((m : R) + 1) * constantCoeff e := by
      rw [he₁]; simp
    have h₂ : constantCoeff e₂ = (m : R) * constantCoeff e₁ := by
      rw [he₂]; simp
    have h₃ : constantCoeff e₃ = (m : R) * constantCoeff e₂ - constantCoeff e₂ := by
      rw [h_le_5059]; simp
    simp only [auxiliary_ring_expression, map_add, map_mul, map_sub, map_pow, constantCoeff_C,
      constantCoeff_X, hX, hp0, h₃, h₂, h₁, map_ofNat, ring_sequence_term]
    push_cast
    ring

private theorem transform_coefficient_perturbation (s r₁ r₀ c : R) {ψ : R⟦X⟧} (h₀ : constantCoeff ψ = 0)
    (h₁ : coeff 1 ψ = 1) {n : ℕ} (hn : 2 ≤ n) (δ : R) :
    coeff (n + 1) (power_series_transform s r₁ r₀ c (ψ + C δ * X ^ n)) =
      coeff (n + 1) (power_series_transform s r₁ r₀ c ψ) + ring_sequence_term s r₀ n * δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, hw⟩ := X_dvd_iff.mpr h₀
  obtain ⟨Q, hQ, one_sub_commutes_ad⟩ := perturbation_constant_coeff s r₁ r₀ c w (C δ) m (by omega)
  have hw0 : constantCoeff w = 1 := by
    rw [hw, coeff_succ_X_mul] at h₁
    rw [← coeff_zero_eq_constantCoeff_apply, h₁]
  have hsum : ψ + C δ * X ^ (m + 1) = X * w + X ^ (m + 1) * C δ := by rw [hw]; ring
  have key : power_series_transform s r₁ r₀ c (ψ + C δ * X ^ (m + 1)) =
      power_series_transform s r₁ r₀ c ψ + X ^ (m + 2) * Q := by
    rw [hsum, ← hQ, hw]
    ring
  have h_le_503 : coeff (m + 1 + 1) (X ^ (m + 2) * Q) = constantCoeff Q := by
    rw [mul_comm]
    simpa using coeff_mul_X_pow Q (m + 2) 0
  rw [key, map_add, h_le_503, one_sub_commutes_ad, hw0, constantCoeff_C]
  ring

theorem transform_coeff_perturbation (s r₁ r₀ c : R) {ψ : R⟦X⟧} (h₀ : constantCoeff ψ = 0)
    (h₁ : coeff 1 ψ = 1) {n : ℕ} (hn : 2 ≤ n) (δ : R) :
    coeff (n + 1) (power_series_transform s r₁ r₀ c (ψ + C δ * X ^ n)) =
      coeff (n + 1) (power_series_transform s r₁ r₀ c ψ) + ring_sequence_term s r₀ n * δ :=
  transform_coefficient_perturbation s r₁ r₀ c h₀ h₁ hn δ

theorem x_cube_dvd_transform (s r₁ r₀ c : R) : X ^ 3 ∣ power_series_transform s r₁ r₀ c X := by
  unfold power_series_transform
  simp only [derivative_X, Derivation.map_one_eq_zero, map_zero]
  exact ⟨(2 * C s * C c ^ 2 + C r₁ * C c - 2 * C c * C s - C r₁ * C c ^ 2) * X ^ 2 +
      (C s ^ 2 * C c ^ 2 + C r₀ - C s ^ 2 - C r₀ * C c ^ 2) * X +
      (C s ^ 2 * C r₁ * C c + 2 * C s * C r₀ - C s ^ 2 * C r₁ - 2 * C c * C s * C r₀), by ring⟩

end Corollaries_1
