module

public import P.SublatticeShiftAndTailConditions_M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem one_lt_prime_rat : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt

private theorem prime_neg_zpow_pos (m : ℤ) : (0 : ℚ) < (ℓ : ℚ) ^ (-m) := zpow_pos (one_pos.trans one_lt_prime_rat) _

private theorem zpow_neg_add (m k : ℤ) : (ℓ : ℚ) ^ (-(m + k)) = (ℓ : ℚ) ^ (-m) * (ℓ : ℚ) ^ (-k) := by
  rw [neg_add, zpow_add₀ (one_pos.trans one_lt_prime_rat).ne']

private theorem padic_norm_le_pow_neg_valuation (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_nonzero hc).le

namespace rational_functional_condition

theorem mono (h : rational_functional_condition ℓ m S) (hk : k ≤ m) : rational_functional_condition ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ one_lt_prime_rat.le (neg_le_neg hk))

theorem regular_of_integral_fraction (h : Integral S) : rational_functional_condition ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simpa [hn] using padicNorm.of_int n

theorem pol_100 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, rational_functional_condition ℓ m (t j)) :
    rational_functional_condition ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (prime_neg_zpow_pos m).le

theorem add {S' : (∀ v, X v) → ℚ} (h : rational_functional_condition ℓ m S) (h' : rational_functional_condition ℓ m S') : rational_functional_condition ℓ m (S + S') := fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem fg_adjoin_and_is_transcendence_basis {S' : (∀ v, X v) → ℚ} (h : rational_functional_condition ℓ m S) (h' : rational_functional_condition ℓ m S') : rational_functional_condition ℓ m (S - S') := fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem exists_bounded_integer_kernel_generators (hS : rational_functional_condition ℓ m S) (hT : rational_functional_condition ℓ k T) : rational_functional_condition ℓ (m + k) (exists_bounded_integer_kernel_generators S T) := fun x => by
  rw [exists_bounded_integer_kernel_generators, padicNorm.mul, zpow_neg_add]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (prime_neg_zpow_pos m).le

theorem rational_functional_smul (h : rational_functional_condition ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) : rational_functional_condition ℓ (m + k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, padicNorm.mul, zpow_neg_add]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (prime_neg_zpow_pos m).le

theorem smul (h : rational_functional_condition ℓ m S) (c : ℚ) : rational_functional_condition ℓ (m + padicValRat ℓ c) (c • S) := h.rational_functional_smul (padic_norm_le_pow_neg_valuation c)

theorem functional_condition_of_linear_combination (h : rational_functional_condition ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ) (hS : ∀ x, S x = ∑ z, a x z * T z) :
    rational_functional_condition ℓ m S := fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (prime_neg_zpow_pos m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem map_sum_bilinear_columns (h : rational_functional_condition ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    rational_functional_condition ℓ m (map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) T) :=
  h.functional_condition_of_linear_combination (fun x z => ∏ v, A v (x v) (z v)) fun x => by simp [map_sum_bilinear_columns]

theorem exists_bounded_integer_relation_2 {b : ℕ} (h : rational_functional_condition ℓ b S) (hS : Integral S) (x : ∀ v, X v) : ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; rfl⟩

end rational_functional_condition

theorem exists_rational_functional_bound (S : (∀ v, X v) → ℚ) : ∃ m, rational_functional_condition ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_le_pow_neg_valuation _).trans (zpow_le_zpow_right₀ one_lt_prime_rat.le (neg_le_neg (hm x)))⟩

theorem exists_valuation_le_sum_valuation {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ} (h : ∀ j, rational_functional_condition ℓ (m j) (t j))
    {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra hlt
  have := rational_functional_condition.pol_100 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ one_lt_prime_rat] at this
  omega

private theorem den_coprime_of_padic_norm_le_one {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum : padicNorm ℓ (c.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hnum
  have := (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum

theorem rational_functional_condition.exists_bounded_integral_multiplier (h : rational_functional_condition ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ rational_functional_condition ℓ b (S - (M : ℚ) • S) := by
  set d := ∏ x, (S x).den
  have hd : d.Coprime (ℓ ^ b) :=
    (Nat.Coprime.prod_left fun x _ => den_coprime_of_padic_norm_le_one (by simpa using h x)).pow_right b
  have hφ : (ℓ ^ b).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hk, Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd := padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.rational_functional_smul hdvd

end Ari_102.FiniteConfigurations
