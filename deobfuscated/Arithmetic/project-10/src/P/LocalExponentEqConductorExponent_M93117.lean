module

public import P.PrimeCurveCondition_M60503

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

private noncomputable def curve_level_count (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    conductorExponent_1 ((W.baseChange ℚ).baseChange ℚ_[n])
  else 0

private theorem local_exponent_eq_conductor_exponent (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    curve_level_count W p = conductorExponent_1 ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  simp [curve_level_count, hp.out]

private theorem conductor_exponent_bounds_of_bad_reduction (parabolic_lie_automorphism_exp_of_nilpotent_ad : curve_prime_estimate) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal_1 W) {p : ℕ} (hp : p ∈ W.Δ.natAbs.primeFactors) :
    (¬ (p : ℤ) ∣ W.c₄ → curve_level_count W p = 1) ∧
      ((p : ℤ) ∣ W.c₄ → 2 ≤ curve_level_count W p ∧ curve_level_count W p ≤ 2 + padicValNat p 1728) := by
  obtain ⟨hpr, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  have h := parabolic_lie_automorphism_exp_of_nilpotent_ad W p hΔ hW _ (local_exponent_eq_conductor_exponent W)
  have hd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr hdvd
  exact ⟨h.2.1 hd, h.2.2 hd⟩

private theorem conductor_eq_product_of_globally_minimal (parabolic_lie_automorphism_exp_of_nilpotent_ad : curve_prime_estimate) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal_1 W) :
    conductor_1 (W.baseChange ℚ) = ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ curve_level_count W p := by
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ curve_level_count W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    refine hp ?_
    dsimp only
    rw [(parabolic_lie_automorphism_exp_of_nilpotent_ad W p hΔ hW _ (local_exponent_eq_conductor_exponent W)).1 (mt Int.natCast_dvd.mp hdvd), pow_zero]
  have hfin : conductor_1 (W.baseChange ℚ) = ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ curve_level_count W p :=
    finprod_congr fun p ↦ by simp [curve_level_count, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ curve_level_count W n),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp]

private theorem prod_padic_val_pow_dvd {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, p ^ padicValNat p n ∣ n := by
  rw [Finset.prod_congr rfl fun p hp ↦ by rw [← Nat.factorization_def n (hS p hp)]]
  calc ∏ p ∈ S, p ^ n.factorization p
      ∣ ∏ p ∈ S ∪ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

theorem local_curve_estimate : prime_power_reduction_condition := by
  intro parabolic_lie_automorphism_exp_of_nilpotent_ad
  refine ⟨fun W hΔ hW ↦ ?_, fun W hΔ hW ↦ ?_⟩
  · rw [conductor_eq_product_of_globally_minimal parabolic_lie_automorphism_exp_of_nilpotent_ad hΔ hW, weierstrass_conductor_1, integer_pair_size]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_⟩
    have h := conductor_exponent_bounds_of_bad_reduction parabolic_lie_automorphism_exp_of_nilpotent_ad hΔ hW hp
    split_ifs with hc
    · exact pow_dvd_pow p (h.2 hc).1
    · rw [h.1 hc, pow_one]
  · rw [conductor_eq_product_of_globally_minimal parabolic_lie_automorphism_exp_of_nilpotent_ad hΔ hW, weierstrass_conductor_1, integer_pair_size]
    calc ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ curve_level_count W p
        ∣ ∏ p ∈ W.Δ.natAbs.primeFactors,
            ((if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * p ^ padicValNat p 1728) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
            have h := conductor_exponent_bounds_of_bad_reduction parabolic_lie_automorphism_exp_of_nilpotent_ad hΔ hW hp
            split_ifs with hc
            · rw [← pow_add]
              exact pow_dvd_pow p (h.2 hc).2
            · rw [h.1 hc, pow_one]
              exact dvd_mul_right p _
      _ = (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) *
            ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ padicValNat p 1728 :=
          Finset.prod_mul_distrib
      _ ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
          rw [mul_comm]
          exact mul_dvd_mul_right (prod_padic_val_pow_dvd (by norm_num) _
            fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _

end Corollaries_1
