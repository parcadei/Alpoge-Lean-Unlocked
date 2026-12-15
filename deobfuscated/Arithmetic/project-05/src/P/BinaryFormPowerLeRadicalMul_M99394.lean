module
public import P.PolynomialBoundSpec_M16620
public import P.AbsCoeffProdShiftsLe_M40891

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Polynomial

theorem binary_form_power_le_radical_mul {K : ℕ → ℕ → ℕ → ℕ} (hK : joint_polynomial_bound_condition K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (naturalRadical_1 (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have eva_108 : differential_exactness (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [homogeneous_eval_prod_linear, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (separable_prod_X_add_C s) (W ^ s.card) n (abs_coeff_prod_shifts_le hs) a b hcop eva_108
  rw [nat_degree_prod_linear_1, homogeneous_eval_prod_linear, hcast, Int.natAbs_natCast] at h
  simpa using h

end Corollaries_1
