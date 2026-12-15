module
public import P.PairCostLeOfMinimal_M14627
public import Q.AdBracketEigenvalueAdd_M15210

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open scoped ENNReal

theorem monomial_weight_sum_bound_1 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    monomial_weight_sum p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ siegel_family_bound p v)⁻¹ := by
  rw [← MultivariatePolynomial_2.tsum_prod_pow_eq_prod_inv]
  unfold monomial_weight_sum
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem monomial_weight_sum_shift (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    monomial_weight_sum p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      monomial_weight_sum p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [monomial_weight_sum_bound_1]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : siegel_family_bound p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def prime_tail_mass (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem root_half_pow {N : ℕ} (hN : N ≠ 0) : prime_tail_mass N ^ N = 2⁻¹ := by
  unfold prime_tail_mass
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem prime_weight_pos (N : ℕ) : 0 < prime_tail_mass N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem prime_weight_lt_one {N : ℕ} (hN : N ≠ 0) : prime_tail_mass N < 1 := by
  by_contra h
  have h1 : 1 ≤ prime_tail_mass N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [root_half_pow hN] at h1
  exact absurd h1 (by norm_num)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_extended_weight_bound : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.exists_finite_nonzero_monomial_weight_sum p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.prime_weight_lt_one hN
  exact ⟨_, w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.prime_weight_pos _, hx, w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.root_half_pow hN,
    w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.monomial_weight_sum_shift p hx⟩
