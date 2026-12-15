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
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, constant_frobenius_pow]

theorem exists_eq_prime_pow {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem siegel_family_monic_estimate {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, polynomial_pair_index f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_eq_prime_pow hf
    obtain ⟨g₁, rfl⟩ := exists_eq_prime_pow hg
    rw [polynomial_pair_index_pow] at hD hn
    have h_le_6526 := right_ne_zero_of_mul hD
    have hlt : polynomial_pair_index f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero h_le_6526
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_loc_19809⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) h_le_6526 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_loc_19809⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem finite_place_order_frobenius {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : finite_place_order v (polynomial_pair_index (f ^ p ^ i) (g ^ p ^ i)) (projective_polynomial_combination v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) := by
  rw [polynomial_pair_index_pow, projective_combination_frobenius, finite_place_order_pow_3 fun h0 => hD (pair_index_zero_of_combination_zero h h0)]

theorem weighted_order_sum_frobenius_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * polynomial_pair_index f g + 1) * weighted_order_sum (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : polynomial_pair_index f g ≠ 0 := by
    intro h0
    apply hW
    have hf := nat_degree_le_pair_index f g
    have hg := nat_degree_right_le_pair_index f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have h_loc_1282 := sum_projective_orders_bound hW N
  rw [projective_combination_index_bound a N h.pow (by rw [polynomial_pair_index_pow]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [finite_place_order_frobenius h hD i, polynomial_pair_index_pow]
  rw [h3] at h_loc_1282
  set D := polynomial_pair_index f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * finite_place_order x D (projective_polynomial_combination x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * finite_place_order x D (projective_polynomial_combination x f g)) := by
    intro x _
    generalize ((p ^ i * finite_place_order x D (projective_polynomial_combination x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * finite_place_order x D (projective_polynomial_combination x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * finite_place_order x D (projective_polynomial_combination x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have analytic_norm_bound_eq := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum analytic_norm_bound_eq ⊢
  linarith

theorem order_bound_of_zero_local_order {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) {v : OnePoint k} (wed_100 : v ∈ N)
    (ho : finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) = 0) : weighted_order_sum (fun _ => a) N f g ≤ 0 := by
  classical
  rw [projective_combination_index_bound a N h hD, ← Finset.add_sum_erase N _ wed_100, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * finite_place_order w (polynomial_pair_index f g) (projective_polynomial_combination w f g) - a) ≤ polynomial_pair_index f g := by
    intro w _
    have := projective_order_le h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem wed_100, h3] at this
  simp at this
  omega

theorem pair_index_mul_x_pow {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    polynomial_pair_index f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [polynomial_pair_index, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem weighted_order_shift_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    weighted_order_sum (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := pair_index_mul_x_pow h
  have := weighted_order_coprime_bound a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem weighted_order_le_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * weighted_order_sum (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : polynomial_pair_index f g = 0
  · have := weighted_order_sum_le_of_index_zero a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_loc_19809⟩ := siegel_family_monic_estimate h hD
  have h_loc_8654 : polynomial_pair_index f₀ g₀ ≠ 0 := by
    rw [polynomial_pair_index_pow] at hD
    exact right_ne_zero_of_mul hD
  have hb := weighted_order_sum_frobenius_bound a h3 h₀ h_loc_19809 i
  by_cases h1 : polynomial_pair_index f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, finite_place_order v (polynomial_pair_index f₀ g₀) (projective_polynomial_combination v f₀ g₀) = 0
    · obtain ⟨v, wed_100, ho⟩ := hz
      have := order_bound_of_zero_local_order a h3 h hD wed_100 (by rw [finite_place_order_frobenius h₀ h_loc_8654, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := eq_mul_variable_of_three_fixed_points h1 h3 fun v wed_100 => h1 ▸ hz v wed_100
      rw [mul_pow] at h ⊢
      have := weighted_order_shift_le a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ polynomial_pair_index f₀ g₀ := by omega
    rcases le_or_gt 0 (weighted_order_sum (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem weighted_order_sum_prime_power (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    weighted_order_sum (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : polynomial_pair_index (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [polynomial_pair_index]
  have ho : ∀ v : OnePoint (ZMod p), finite_place_order v (p ^ e) (projective_polynomial_combination v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [projective_combination_coe, finite_place_order_eq_multiplicity, mul_one, ← constant_frobenius_pow v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [projective_combination_index_bound a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem rational_map_frobenius_eq_id (e : ℕ) : rational_map_apply (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [rational_map_apply, polynomial_pair_index, tangent_minor_cross_identity, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [rational_map_apply, tangent_minor_cross_identity, ZMod.pow_card_pow]

end Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2
