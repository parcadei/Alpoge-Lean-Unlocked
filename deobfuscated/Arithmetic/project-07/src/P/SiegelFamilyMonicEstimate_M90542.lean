module

public import P.WronskianSubConstMul_M65112

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

variable {p : ℕ} [Fact p.Prime]

theorem constant_frobenius_pow (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem projective_combination_frobenius (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    projective_polynomial_combination v (f ^ p ^ i) (g ^ p ^ i) = projective_polynomial_combination v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [projective_combination_coe, projective_combination_coe, sub_pow_char_pow, mul_pow, constant_frobenius_pow]

theorem exists_eq_prime_pow {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem siegel_family_monic_estimate {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : polynomial_pair_index f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_eq_prime_pow hf
    obtain ⟨g₁, rfl⟩ := exists_eq_prime_pow hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [polynomial_pair_index_pow] at hD hn
    have h_le_6526 : polynomial_pair_index f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : polynomial_pair_index f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h_le_6526) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_loc_19809⟩ := ih _ hlt h₁ h_le_6526 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_loc_19809⟩

theorem finite_place_order_frobenius {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : finite_place_order v (polynomial_pair_index (f ^ p ^ i) (g ^ p ^ i)) (projective_polynomial_combination v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) := by
  rw [polynomial_pair_index_pow, projective_combination_frobenius, finite_place_order_pow_3 fun e => hD (pair_index_zero_of_combination_zero h e)]

theorem weighted_order_sum_frobenius_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * polynomial_pair_index f g + 1) * weighted_order_sum (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have exists_weighted_homogeneous_monic_relation := wronskian_degree_bound hW
  have hD : polynomial_pair_index f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := sum_projective_orders_bound hW N
  rw [projective_combination_index_bound a N h.pow (by rw [polynomial_pair_index_pow]; exact mul_ne_zero hq hD)]
  simp only [finite_place_order_frobenius h hD]
  rw [polynomial_pair_index_pow]
  set D := polynomial_pair_index f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => finite_place_order v D (projective_polynomial_combination v f g)
  have h_loc_5629 : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum h_loc_5629
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem order_bound_of_zero_local_order {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) {v : OnePoint k} (wed_100 : v ∈ N)
    (ho : finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) = 0) : weighted_order_sum (fun _ => a) N f g ≤ 0 := by
  classical
  rw [projective_combination_index_bound a N h hD, ← Finset.add_sum_erase N _ wed_100, ho]
  have h_loc_5629 : ∀ w ∈ N.erase v, min (a : ℤ) (2 * finite_place_order w (polynomial_pair_index f g) (projective_polynomial_combination w f g) - a) ≤ polynomial_pair_index f g := by
    intro w _
    have := projective_order_le h hD w
    omega
  have hs := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_const, Finset.card_erase_of_mem wed_100, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem pair_index_mul_x_pow {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    polynomial_pair_index f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [polynomial_pair_index, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem weighted_order_shift_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    weighted_order_sum (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := weighted_order_coprime_bound a N h (by rwa [pair_index_mul_x_pow h])
  rw [pair_index_mul_x_pow h, h3] at this
  omega

theorem weighted_order_le_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * weighted_order_sum (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : polynomial_pair_index f g = 0
  · have := weighted_order_sum_le_of_index_zero a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : weighted_order_sum (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := siegel_family_monic_estimate h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_loc_8654 : polynomial_pair_index f₀ g₀ ≠ 0 := fun e => hD (by rw [polynomial_pair_index_pow, e, mul_zero])
  by_cases h₁ : polynomial_pair_index f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, finite_place_order v 1 (projective_polynomial_combination v f₀ g₀) ≠ 0 := fun v wed_100 e =>
      hneg (order_bound_of_zero_local_order a h3 h hD wed_100 (by rw [finite_place_order_frobenius h₀ h_loc_8654, h₁, e, mul_zero]))
    obtain rfl := eq_mul_variable_of_three_fixed_points h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := weighted_order_shift_le a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := weighted_order_sum_frobenius_bound a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ polynomial_pair_index f₀ g₀ := by omega
    left
    nlinarith

theorem weighted_order_sum_prime_power (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    weighted_order_sum (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : polynomial_pair_index (1 : (ZMod p)[X]) X = 1 := by simp [polynomial_pair_index]
  have hD : polynomial_pair_index (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [polynomial_pair_index]
  have ho : ∀ v : OnePoint (ZMod p), finite_place_order v (p ^ e) (projective_polynomial_combination v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [finite_place_order_eq_multiplicity, projective_combination_coe, mul_one, ← constant_frobenius_pow v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [projective_combination_index_bound a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem rational_map_frobenius_eq_id (e : ℕ) : rational_map_apply (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : polynomial_pair_index (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [polynomial_pair_index]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [rational_map_apply, hD, tangent_minor_cross_identity, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [rational_map_apply, tangent_minor_cross_identity, ZMod.pow_card_pow]

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
