import Mathlib

noncomputable section

open Polynomial

namespace w_arith.Hyperbolic_1.PolynomialDifferentials_3

variable {V : Type*} [SeminormedAddCommGroup V] {n : ℕ}

def complex_differential_polynomial_condition (f : V → ℂ) : Prop :=
  ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ p q : V,
    ‖f p‖ ≤ C * (1 + ‖p‖) ^ D ∧ ‖f p - f q‖ ≤ C * (1 + ‖p‖ + ‖q‖) ^ D * ‖p - q‖

private theorem one_le_one_add_norm (p : V) : 1 ≤ 1 + ‖p‖ := by
  have := norm_nonneg p; linarith

private theorem one_le_one_add_norm_add_norm_1 (p q : V) : 1 ≤ 1 + ‖p‖ + ‖q‖ := by
  have := norm_nonneg p; have := norm_nonneg q; linarith

private theorem one_add_norm_left_le_1 (p q : V) : 1 + ‖p‖ ≤ 1 + ‖p‖ + ‖q‖ := by
  have := norm_nonneg q; linarith

private theorem one_add_norm_right_le (p q : V) : 1 + ‖q‖ ≤ 1 + ‖p‖ + ‖q‖ := by
  have := norm_nonneg p; linarith

theorem differential_condition_const (c : ℂ) : complex_differential_polynomial_condition (fun _ : V => c) :=
  ⟨‖c‖, 0, norm_nonneg c, fun p q => ⟨by simp, by simp; positivity⟩⟩

theorem differential_condition_of_lipschitz {f : V → ℂ} (h₀ : ∀ p, ‖f p‖ ≤ ‖p‖) (h₁ : ∀ p q, ‖f p - f q‖ ≤ ‖p - q‖) :
    complex_differential_polynomial_condition f := by
  refine ⟨1, 1, zero_le_one, fun p q => ⟨?_, ?_⟩⟩
  · have := h₀ p; have := norm_nonneg p; simp only [one_mul, pow_one]; linarith
  · simp only [one_mul, pow_one]
    calc ‖f p - f q‖ ≤ ‖p - q‖ := h₁ p q
      _ ≤ (1 + ‖p‖ + ‖q‖) * ‖p - q‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_one_add_norm_add_norm_1 p q)

theorem complex_differential_polynomial_condition.add {f g : V → ℂ} (hf : complex_differential_polynomial_condition f) (hg : complex_differential_polynomial_condition g) :
    complex_differential_polynomial_condition (fun p => f p + g p) := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, D₁ + D₂, add_nonneg hC₁ hC₂, fun p q => ⟨?_, ?_⟩⟩
  · have e₁ : (1 + ‖p‖) ^ D₁ ≤ (1 + ‖p‖) ^ (D₁ + D₂) := pow_le_pow_right₀ (one_le_one_add_norm p) (by omega)
    have e₂ : (1 + ‖p‖) ^ D₂ ≤ (1 + ‖p‖) ^ (D₁ + D₂) := pow_le_pow_right₀ (one_le_one_add_norm p) (by omega)
    calc ‖f p + g p‖ ≤ ‖f p‖ + ‖g p‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖p‖) ^ D₁ + C₂ * (1 + ‖p‖) ^ D₂ := add_le_add (h₁ p q).1 (h₂ p q).1
      _ ≤ C₁ * (1 + ‖p‖) ^ (D₁ + D₂) + C₂ * (1 + ‖p‖) ^ (D₁ + D₂) := by gcongr
      _ = (C₁ + C₂) * (1 + ‖p‖) ^ (D₁ + D₂) := by ring
  · have e₁ : (1 + ‖p‖ + ‖q‖) ^ D₁ ≤ (1 + ‖p‖ + ‖q‖) ^ (D₁ + D₂) :=
      pow_le_pow_right₀ (one_le_one_add_norm_add_norm_1 p q) (by omega)
    have e₂ : (1 + ‖p‖ + ‖q‖) ^ D₂ ≤ (1 + ‖p‖ + ‖q‖) ^ (D₁ + D₂) :=
      pow_le_pow_right₀ (one_le_one_add_norm_add_norm_1 p q) (by omega)
    have hn := norm_nonneg (p - q)
    calc ‖f p + g p - (f q + g q)‖ = ‖(f p - f q) + (g p - g q)‖ := by ring_nf
      _ ≤ ‖f p - f q‖ + ‖g p - g q‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖p‖ + ‖q‖) ^ D₁ * ‖p - q‖ + C₂ * (1 + ‖p‖ + ‖q‖) ^ D₂ * ‖p - q‖ :=
          add_le_add (h₁ p q).2 (h₂ p q).2
      _ ≤ C₁ * (1 + ‖p‖ + ‖q‖) ^ (D₁ + D₂) * ‖p - q‖ + C₂ * (1 + ‖p‖ + ‖q‖) ^ (D₁ + D₂) * ‖p - q‖ := by
          gcongr
      _ = (C₁ + C₂) * (1 + ‖p‖ + ‖q‖) ^ (D₁ + D₂) * ‖p - q‖ := by ring

theorem complex_differential_polynomial_condition.mul {f g : V → ℂ} (hf : complex_differential_polynomial_condition f) (hg : complex_differential_polynomial_condition g) :
    complex_differential_polynomial_condition (fun p => f p * g p) := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := hg
  refine ⟨2 * (C₁ * C₂), D₁ + D₂, by positivity, fun p q => ⟨?_, ?_⟩⟩
  · have hb := one_le_one_add_norm p
    calc ‖f p * g p‖ = ‖f p‖ * ‖g p‖ := norm_mul _ _
      _ ≤ (C₁ * (1 + ‖p‖) ^ D₁) * (C₂ * (1 + ‖p‖) ^ D₂) :=
          mul_le_mul (h₁ p q).1 (h₂ p q).1 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (1 + ‖p‖) ^ (D₁ + D₂) := by ring
      _ ≤ 2 * (C₁ * C₂) * (1 + ‖p‖) ^ (D₁ + D₂) := by
          have : 0 ≤ (C₁ * C₂) * (1 + ‖p‖) ^ (D₁ + D₂) := by positivity
          linarith
  · have hb := one_le_one_add_norm_add_norm_1 p q
    have hn := norm_nonneg (p - q)
    have a₁ : ‖f p‖ ≤ C₁ * (1 + ‖p‖ + ‖q‖) ^ D₁ := (h₁ p q).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_norm_left_le_1 p q) _) hC₁)
    have a₂ : ‖g q‖ ≤ C₂ * (1 + ‖p‖ + ‖q‖) ^ D₂ := (h₂ q p).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_norm_right_le p q) _) hC₂)
    have b₁ : ‖f p - f q‖ ≤ C₁ * (1 + ‖p‖ + ‖q‖) ^ D₁ * ‖p - q‖ := (h₁ p q).2
    have b₂ : ‖g p - g q‖ ≤ C₂ * (1 + ‖p‖ + ‖q‖) ^ D₂ * ‖p - q‖ := (h₂ p q).2
    calc ‖f p * g p - f q * g q‖ = ‖f p * (g p - g q) + (f p - f q) * g q‖ := by ring_nf
      _ ≤ ‖f p‖ * ‖g p - g q‖ + ‖f p - f q‖ * ‖g q‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (C₁ * (1 + ‖p‖ + ‖q‖) ^ D₁) * (C₂ * (1 + ‖p‖ + ‖q‖) ^ D₂ * ‖p - q‖) +
            (C₁ * (1 + ‖p‖ + ‖q‖) ^ D₁ * ‖p - q‖) * (C₂ * (1 + ‖p‖ + ‖q‖) ^ D₂) := by
          gcongr
      _ = 2 * (C₁ * C₂) * (1 + ‖p‖ + ‖q‖) ^ (D₁ + D₂) * ‖p - q‖ := by ring

theorem complex_differential_polynomial_condition.pow {f : V → ℂ} (hf : complex_differential_polynomial_condition f) (k : ℕ) : complex_differential_polynomial_condition (fun p => f p ^ k) := by
  induction k with
  | zero => simpa using differential_condition_const (V := V) 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem complex_differential_polynomial_condition.comp {W : Type*} [SeminormedAddCommGroup W] {f : V → ℂ} (hf : complex_differential_polynomial_condition f)
    {g : W → V} (h₀ : ∀ p, ‖g p‖ ≤ ‖p‖) (h₁ : ∀ p q, ‖g p - g q‖ ≤ ‖p - q‖) :
    complex_differential_polynomial_condition (fun p => f (g p)) := by
  obtain ⟨C, D, hC, h⟩ := hf
  refine ⟨C, D, hC, fun p q => ⟨?_, ?_⟩⟩
  · refine (h (g p) (g q)).1.trans ?_
    have := norm_nonneg (g p)
    gcongr; exact h₀ p
  · refine (h (g p) (g q)).2.trans ?_
    have := norm_nonneg (g p); have := norm_nonneg (g q)
    gcongr
    · exact h₀ p
    · exact h₀ q
    · exact h₁ p q

theorem evaluation_differential_polynomial_condition (Δ : MvPolynomial (Fin n) ℂ) :
    complex_differential_polynomial_condition (fun ξ : Fin n → ℂ => MvPolynomial.eval ξ Δ) := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simpa using differential_condition_const (V := Fin n → ℂ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have hX : complex_differential_polynomial_condition (fun ξ : Fin n → ℂ => ξ i) :=
      differential_condition_of_lipschitz (fun ξ => norm_le_pi_norm ξ i) (fun ξ η => by
        simpa using norm_le_pi_norm (ξ - η) i)
    simpa using hp.mul hX

theorem differential_condition_polynomial_eval (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    complex_differential_polynomial_condition (fun p : (Fin n → ℂ) × ℂ => S.eval₂ (MvPolynomial.eval p.1) p.2) := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | monomial k a =>
    have h₁ : complex_differential_polynomial_condition (fun p : (Fin n → ℂ) × ℂ => MvPolynomial.eval p.1 a) :=
      (evaluation_differential_polynomial_condition a).comp (fun p => norm_fst_le p) (fun p q => by
        simpa using norm_fst_le (p - q))
    have h₂ : complex_differential_polynomial_condition (fun p : (Fin n → ℂ) × ℂ => p.2) :=
      differential_condition_of_lipschitz (fun p => norm_snd_le p) (fun p q => by simpa using norm_snd_le (p - q))
    simpa [eval₂_monomial] using h₁.mul (h₂.pow k)

theorem differentiable_polynomial_eval (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Differentiable ℂ (fun p : (Fin n → ℂ) × ℂ => S.eval₂ (MvPolynomial.eval p.1) p.2) := by
  have h_cont_63 : ∀ Δ : MvPolynomial (Fin n) ℂ,
      Differentiable ℂ (fun p : (Fin n → ℂ) × ℂ => MvPolynomial.eval p.1 Δ) := by
    intro Δ
    induction Δ using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; fun_prop
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      have : Differentiable ℂ (fun p : (Fin n → ℂ) × ℂ => p.1 i) := by fun_prop
      simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul this
  induction S using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | monomial k a =>
    simp only [eval₂_monomial]
    exact (h_cont_63 a).mul (differentiable_snd.pow k)

theorem has_deriv_at_eval_of_stationary_coeffs (S : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : Fin n → ℂ) (s : ℂ) :
    HasDerivAt (fun s => S.eval₂ (MvPolynomial.eval ξ) s)
      (S.derivative.eval₂ (MvPolynomial.eval ξ) s) s := by
  have := (S.map (MvPolynomial.eval ξ)).hasDerivAt s
  simpa [eval_map, derivative_map] using this

theorem norm_root_le_one_add_sum_coeff_norm {Q : Polynomial ℂ} (hQ : Q.Monic) {s : ℂ} (hs : Q.eval s = 0) :
    ‖s‖ ≤ 1 + ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ := by
  have hsum : 0 ≤ ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖s‖ ≤ 1
  · linarith
  push Not at h1
  set d := Q.natDegree with hd
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : s ^ d = -∑ k ∈ Finset.range d, Q.coeff k * s ^ k := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← hd] at hs
    have hlead : Q.coeff d = 1 := hQ.coeff_natDegree
    rw [hlead, one_mul] at hs
    linear_combination hs
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0] at parabolic_lie_automorphism_exp_of_nilpotent_ad; simp at parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hle : ‖s‖ ^ d ≤ (∑ k ∈ Finset.range d, ‖Q.coeff k‖) * ‖s‖ ^ (d - 1) := by
    calc ‖s‖ ^ d = ‖∑ k ∈ Finset.range d, Q.coeff k * s ^ k‖ := by rw [← norm_pow, parabolic_lie_automorphism_exp_of_nilpotent_ad, norm_neg]
      _ ≤ ∑ k ∈ Finset.range d, ‖Q.coeff k * s ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d, ‖Q.coeff k‖ * ‖s‖ ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          gcongr
          · exact h1.le
          · have := Finset.mem_range.mp hk; omega
      _ = (∑ k ∈ Finset.range d, ‖Q.coeff k‖) * ‖s‖ ^ (d - 1) := by rw [Finset.sum_mul]
  have ten_101 : ‖s‖ ^ d = ‖s‖ * ‖s‖ ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 0 < ‖s‖ ^ (d - 1) := by positivity
  rw [ten_101] at hle
  have := le_of_mul_le_mul_right hle hp
  linarith

theorem exists_polynomial_growth_bound_for_roots (P : Polynomial (MvPolynomial (Fin n) ℂ)) (hP : P.Monic) :
    ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ (ξ : Fin n → ℂ) (s : ℂ), P.eval₂ (MvPolynomial.eval ξ) s = 0 →
      ‖s‖ ≤ C * (1 + ‖ξ‖) ^ D := by
  have hk : ∀ k : ℕ, ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ ξ : Fin n → ℂ,
      ‖MvPolynomial.eval ξ (P.coeff k)‖ ≤ C * (1 + ‖ξ‖) ^ D := by
    intro k
    obtain ⟨C, D, hC, h⟩ := evaluation_differential_polynomial_condition (P.coeff k)
    exact ⟨C, D, hC, fun ξ => (h ξ ξ).1⟩
  choose fin_succ_index bidegree_component_1 h_le_7483 hk using hk
  set d := P.natDegree
  refine ⟨1 + ∑ k ∈ Finset.range d, fin_succ_index k, ∑ k ∈ Finset.range d, bidegree_component_1 k,
    by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range d) => h_le_7483 k; linarith, fun ξ s hs => ?_⟩
  set B := 1 + ‖ξ‖
  have hB : 1 ≤ B := one_le_one_add_norm ξ
  set IsHypersurfacePresentation := ∑ k ∈ Finset.range d, bidegree_component_1 k
  have hQ : (P.map (MvPolynomial.eval ξ)).Monic := hP.map _
  have scaled_root_bound : (P.map (MvPolynomial.eval ξ)).eval s = 0 := by rw [eval_map]; exact hs
  have h := norm_root_le_one_add_sum_coeff_norm hQ scaled_root_bound
  rw [hP.natDegree_map] at h
  simp only [coeff_map] at h
  have hBD : 1 ≤ B ^ IsHypersurfacePresentation := one_le_pow₀ hB
  calc ‖s‖ ≤ 1 + ∑ k ∈ Finset.range d, ‖MvPolynomial.eval ξ (P.coeff k)‖ := h
    _ ≤ 1 + ∑ k ∈ Finset.range d, fin_succ_index k * B ^ IsHypersurfacePresentation := by
        gcongr with k hk'
        exact (hk k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB
          (Finset.single_le_sum (fun j _ => Nat.zero_le (bidegree_component_1 j)) hk')) (h_le_7483 k))
    _ ≤ (1 + ∑ k ∈ Finset.range d, fin_succ_index k) * B ^ IsHypersurfacePresentation := by
        rw [← Finset.sum_mul, add_mul, one_mul]; linarith

theorem complex_differential_polynomial_condition.exists_chart_denominator_outside_prime {f : V → ℂ} (hf : complex_differential_polynomial_condition f) : ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧
    ∀ p₀ p q : V, ‖p - p₀‖ ≤ 1 → ‖q - p₀‖ ≤ 1 → ‖f p - f q‖ ≤ C * (1 + ‖p₀‖) ^ D * ‖p - q‖ := by
  obtain ⟨C, D, hC, h⟩ := hf
  refine ⟨C * 3 ^ D, D, by positivity, fun p₀ p q hp hq => (h p q).2.trans ?_⟩
  have hp' : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have := norm_le_insert' p p₀; linarith
  have hq' : ‖q‖ ≤ ‖p₀‖ + 1 := by
    have := norm_le_insert' q p₀; linarith
  have hb : 1 + ‖p‖ + ‖q‖ ≤ 3 * (1 + ‖p₀‖) := by
    have := norm_nonneg p₀; linarith
  have := one_le_one_add_norm_add_norm_1 p q
  calc C * (1 + ‖p‖ + ‖q‖) ^ D * ‖p - q‖ ≤ C * (3 * (1 + ‖p₀‖)) ^ D * ‖p - q‖ := by gcongr
    _ = C * 3 ^ D * (1 + ‖p₀‖) ^ D * ‖p - q‖ := by rw [mul_pow]; ring

end w_arith.Hyperbolic_1.PolynomialDifferentials_3
