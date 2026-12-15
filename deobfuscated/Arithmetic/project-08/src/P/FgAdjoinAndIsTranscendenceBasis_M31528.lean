module
public import P.RatfuncPoleExpansion_M92800

@[expose] public section

namespace Corollaries_1

open Polynomial

variable {L : Type} [Field L]

private def ratfunc_poly_condition (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma ratfunc_condition_of_polynomial (Ψ q : L[X]) : ratfunc_poly_condition Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma ratfunc_poly_condition.add {Ψ : L[X]} {r s : RatFunc L} (hr : ratfunc_poly_condition Ψ r) (hs : ratfunc_poly_condition Ψ s) :
    ratfunc_poly_condition Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma ratfunc_poly_condition.mul {Ψ : L[X]} {r s : RatFunc L} (hr : ratfunc_poly_condition Ψ r) (hs : ratfunc_poly_condition Ψ s) :
    ratfunc_poly_condition Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma ratfunc_poly_condition.exi_106 {Ψ : L[X]} {r : RatFunc L} (hr : ratfunc_poly_condition Ψ r) : ratfunc_poly_condition Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma ratfunc_poly_condition.fg_adjoin_and_is_transcendence_basis {Ψ : L[X]} {r s : RatFunc L} (hr : ratfunc_poly_condition Ψ r) (hs : ratfunc_poly_condition Ψ s) :
    ratfunc_poly_condition Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.exi_106

private lemma ratfunc_poly_condition.pow {Ψ : L[X]} {r : RatFunc L} (hr : ratfunc_poly_condition Ψ r) (m : ℕ) :
    ratfunc_poly_condition Ψ (r ^ m) := by
  induction m with
  | zero => simpa using ratfunc_condition_of_polynomial Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma ratfunc_poly_condition_const (Ψ : L[X]) (c : L) : ratfunc_poly_condition Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact ratfunc_condition_of_polynomial Ψ _

private lemma ratfunc_poly_condition_variable (Ψ : L[X]) : ratfunc_poly_condition Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact ratfunc_condition_of_polynomial Ψ _

private lemma inverse_linear_factor_condition {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    ratfunc_poly_condition Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have eva_108 : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ eva_108, one_mul]

private lemma ratfunc_poly_condition_sum {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, ratfunc_poly_condition Ψ (f k)) : ratfunc_poly_condition Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (ratfunc_poly_condition Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using ratfunc_condition_of_polynomial Ψ 0) h

private lemma ratfunc_poly_condition.ideal_morphism_transport {Ψ : L[X]} {r s : RatFunc L} (hr : ratfunc_poly_condition Ψ r) (h : r = s) :
    ratfunc_poly_condition Ψ s :=
  h ▸ hr

private lemma ratfunc_poly_condition_of_nat (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    ratfunc_poly_condition Ψ (OfNat.ofNat m : RatFunc L) :=
  (ratfunc_condition_of_polynomial Ψ (OfNat.ofNat m : L[X])).ideal_morphism_transport (map_ofNat _ m)

private lemma velu_error_denominator_condition (A B : L) (p : ℕ) (x : ℕ → L) :
    ratfunc_poly_condition (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (sequence_rational_function A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, ratfunc_poly_condition Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact inverse_linear_factor_condition (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have height_ratio_le : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), ratfunc_poly_condition Ψ c →
      ratfunc_poly_condition Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : ratfunc_poly_condition Ψ (weierstrass_rational_function A B p x) := by
    unfold weierstrass_rational_function
    refine (ratfunc_poly_condition_variable Ψ).add (ratfunc_poly_condition_sum _ _ fun k hk => ?_)
    exact ((height_ratio_le k hk _ 1 (ratfunc_poly_condition_const Ψ _)).ideal_morphism_transport (by rw [pow_one])).add
      (height_ratio_le k hk _ 2 ((ratfunc_poly_condition_of_nat Ψ 2).mul (ratfunc_poly_condition_const Ψ _)))
  have hI' : ratfunc_poly_condition Ψ (weierstrass_transform (weierstrass_rational_function A B p x)) := by
    rw [ratfunc_pole_expansion]
    refine (ratfunc_condition_of_polynomial Ψ 1 |>.ideal_morphism_transport (by simp)).add (ratfunc_poly_condition_sum _ _ fun k hk => ?_)
    exact (height_ratio_le k hk _ 2 (ratfunc_poly_condition_const Ψ _).exi_106).fg_adjoin_and_is_transcendence_basis
      (height_ratio_le k hk _ 3 ((ratfunc_poly_condition_of_nat Ψ 4).mul (ratfunc_poly_condition_const Ψ _)))
  have hf : ratfunc_poly_condition Ψ (weierstrass_rational_function_2 A B) := by
    unfold weierstrass_rational_function_2
    exact (((ratfunc_poly_condition_variable Ψ).pow 3).add ((ratfunc_poly_condition_const Ψ A).mul (ratfunc_poly_condition_variable Ψ))).add (ratfunc_poly_condition_const Ψ B)
  unfold sequence_rational_function
  exact (hf.mul (hI'.pow 2)).fg_adjoin_and_is_transcendence_basis ((((hI.pow 3).add ((ratfunc_poly_condition_const Ψ _).mul hI))).add
    (ratfunc_poly_condition_const Ψ _))

theorem velu_error_eq_zero_of_degree_lt (A B : L) (p : ℕ) (x : ℕ → L)
    (h_loc_23654 : ∀ k ∈ Finset.Ico 1 p, (sequence_rational_function A B p x).denom.eval (x k) ≠ 0)
    (exists_weighted_homogeneous_monic_relation : (sequence_rational_function A B p x).num.degree < (sequence_rational_function A B p x).denom.degree) :
    sequence_rational_function A B p x = 0 := by
  set D := sequence_rational_function A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := velu_error_denominator_condition A B p x
  have h_loc_9102 : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have h_ne_158 : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr h_loc_9102
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd h_loc_9102).mpr ⟨q, (eq_div_iff h_ne_158).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact h_loc_23654 k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at exists_weighted_homogeneous_monic_relation
  have hnum : D.num = 0 := by
    by_contra eva_108
    exact absurd (Polynomial.zero_le_degree_iff.mpr eva_108) (not_le.mpr exists_weighted_homogeneous_monic_relation)
  exact RatFunc.num_eq_zero_iff.mp hnum

end Corollaries_1
