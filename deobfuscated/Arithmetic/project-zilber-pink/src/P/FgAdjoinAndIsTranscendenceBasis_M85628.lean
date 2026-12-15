module

public import P.SublatticeShiftAndTailConditions_M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem one_lt_prime_rat : (1 : ℚ) < ℓ := by
  exact_mod_cast hℓ.out.one_lt

private theorem padic_norm_le_pow_neg_valuation (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  unfold padicNorm; split_ifs
  · positivity
  · rfl

private theorem padic_norm_mul_le_neg_pow {a b : ℚ} (ha : padicNorm ℓ a ≤ (ℓ : ℚ) ^ (-m))
    (hb : padicNorm ℓ b ≤ (ℓ : ℚ) ^ (-k)) : padicNorm ℓ (a * b) ≤ (ℓ : ℚ) ^ (-(m + k)) := by
  rw [padicNorm.mul, neg_add, zpow_add₀ (zero_lt_one.trans one_lt_prime_rat).ne']
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

namespace rational_functional_condition

theorem mono (h : rational_functional_condition ℓ m S) (hk : k ≤ m) : rational_functional_condition ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ one_lt_prime_rat.le (neg_le_neg hk))

theorem regular_of_integral_fraction (h : Integral S) : rational_functional_condition ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  rw [hn, neg_zero, zpow_zero]
  exact padicNorm.of_int n

theorem pol_100 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, rational_functional_condition ℓ m (t j)) :
    rational_functional_condition ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (by positivity)

theorem add {S' : (∀ v, X v) → ℚ} (h : rational_functional_condition ℓ m S) (h' : rational_functional_condition ℓ m S') : rational_functional_condition ℓ m (S + S') :=
  fun x => padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem fg_adjoin_and_is_transcendence_basis {S' : (∀ v, X v) → ℚ} (h : rational_functional_condition ℓ m S) (h' : rational_functional_condition ℓ m S') : rational_functional_condition ℓ m (S - S') :=
  fun x => padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem exists_bounded_integer_kernel_generators (hS : rational_functional_condition ℓ m S) (hT : rational_functional_condition ℓ k T) : rational_functional_condition ℓ (m + k) (exists_bounded_integer_kernel_generators S T) := fun z =>
  padic_norm_mul_le_neg_pow (hS _) (hT _)

theorem rational_functional_smul (h : rational_functional_condition ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) :
    rational_functional_condition ℓ (m + k) (c • S) := fun x =>
  (padic_norm_mul_le_neg_pow hc (h x)).trans_eq (by rw [add_comm])

theorem smul (h : rational_functional_condition ℓ m S) (c : ℚ) : rational_functional_condition ℓ (m + padicValRat ℓ c) (c • S) :=
  h.rational_functional_smul (padic_norm_le_pow_neg_valuation c)

theorem functional_condition_of_linear_combination (h : rational_functional_condition ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ)
    (hS : ∀ x, S x = ∑ z, a x z * T z) : rational_functional_condition ℓ m S := fun x => by
  rw [hS x]
  refine padicNorm.sum_le' (fun z _ => ?_) (by positivity)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem map_sum_bilinear_columns (h : rational_functional_condition ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    rational_functional_condition ℓ m (map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T) :=
  h.functional_condition_of_linear_combination (fun x y => ∏ v, A v (x v) (y v)) fun x => by simp [Ari_102.map_sum_bilinear_columns]

theorem exists_bounded_integer_relation_2 {b : ℕ} (h : rational_functional_condition ℓ b S) (hS : Integral S) (x : ∀ v, X v) :
    ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

end rational_functional_condition

theorem exists_rational_functional_bound (S : (∀ v, X v) → ℚ) : ∃ m, rational_functional_condition ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_le_pow_neg_valuation _).trans
    (zpow_le_zpow_right₀ one_lt_prime_rat.le (neg_le_neg (hm x)))⟩

theorem exists_valuation_le_sum_valuation {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ}
    (h : ∀ j, rational_functional_condition ℓ (m j) (t j)) {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) :
    ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra! hc
  have h2 := rational_functional_condition.pol_100 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_iff.2 (hc j))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ one_lt_prime_rat] at h2
  omega

private theorem den_coprime_of_padic_norm_le_one {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
  intro hd
  have hn : padicNorm ℓ c.num = 1 := (padicNorm.int_eq_one_iff _).2 fun hnum =>
    hℓ.out.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 hnum) hd)
  have hden := (padicNorm.nat_lt_one_iff _).2 hd
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hn
  linarith [mul_le_of_le_one_left (padicNorm.nonneg (p := ℓ) (c.den : ℚ)) h]

theorem rational_functional_condition.exists_bounded_integral_multiplier (h : rational_functional_condition ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ rational_functional_condition ℓ b (S - (M : ℚ) • S) := by
  obtain ⟨d, hd, h_loc_17015⟩ : ∃ d : ℕ, d.Coprime ℓ ∧ ∀ x, (S x).den ∣ d :=
    ⟨∏ x, (S x).den, Nat.Coprime.prod_left fun x _ => den_coprime_of_padic_norm_le_one (by simpa using h x),
      fun x => dvd_prod_of_mem _ (mem_univ x)⟩
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he⟩ := (h_loc_17015 x).trans (dvd_pow_self d (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne')
    refine ⟨e * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]
    push_cast
    rw [← Rat.mul_den_eq_num (S x)]
    ring
  · have hc := (padicNorm.dvd_iff_norm_le (p := ℓ) (z := 1 - (d ^ (ℓ ^ b).totient : ℕ))).1
      (by simpa using Nat.modEq_iff_dvd.1 (Nat.ModEq.pow_totient (hd.pow_right b)))
    simpa [sub_mul] using h.rational_functional_smul hc x

end Ari_102.FiniteConfigurations
