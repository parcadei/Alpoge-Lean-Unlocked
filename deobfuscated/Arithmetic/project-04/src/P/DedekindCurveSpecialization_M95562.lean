module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 WeierstrassCurve

private lemma conductor_eq_radical_of_coprime {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    weierstrass_conductor_1 W = naturalRadical_1 W.Δ.natAbs := by
  unfold weierstrass_conductor_1 integer_pair_size naturalRadical_1
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_loc_1467 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_loc_1467 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma radical_le_self {n : ℕ} (hn : n ≠ 0) : naturalRadical_1 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem dedekind_curve_specialization : dedekind_curve_discriminant_hypothesis := by
  intro M hM W p hΔ hcop hN hp h_le_6195
  by_contra h_loc_15676
  obtain ⟨-, h_loc_19723⟩ := hM W p hΔ hcop hp h_le_6195 h_loc_15676
  rw [conductor_eq_radical_of_coprime hcop] at hN
  have := radical_le_self (Int.natAbs_ne_zero.mpr hΔ)
  omega

end Corollaries_1.WeierstrassArithmetic_3
