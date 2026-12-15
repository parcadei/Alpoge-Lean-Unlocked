module
public import P.PermutedDensityOperator_M02563

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core

theorem sum_root_unity_smul {L M : Type} [Field L] [AddCommMonoid M] [Module L M] {ζ : L} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (v : ℕ → M) :
    ∑ k : Fin N, ∑ j ∈ Finset.range N, ζ ^ (j * (k : ℕ)) • v j = (N : L) • v 0 := by
  rw [Finset.sum_comm]
  have hsum : ∀ j ∈ Finset.range N,
      ∑ k : Fin N, ζ ^ (j * (k : ℕ)) • v j = (if j = 0 then (N : L) else 0) • v j := by
    intro j hj
    rw [← Finset.sum_smul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ (j * k)) N]
    split_ifs with h0
    · subst h0
      simp
    · have eva_108 : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hj)
      simp_rw [pow_mul]
      rw [geom_sum_eq eva_108, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
  rw [Finset.sum_congr rfl hsum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    simp only [Finset.mem_range, not_lt, Nat.le_zero] at h
    subst h
    simp

theorem finite_field_index_condition : primitive_root_factorial_sum_identities := by
  intro L _ d s ζ x g π u i hζ
  constructor
  · simp only [TensorDensityOperator.exists_valuation_adapted_coordinates, permuted_density_operator, Bool.false_eq_true, ↓reduceIte, add_zero]
    have h := sum_root_unity_smul (M := L) hζ (fun j => coordinate_transform_triple u (x ((π ^ j) i)))
    simp only [smul_eq_mul, pow_zero, Equiv.Perm.one_apply] at h
    exact h
  · simp only [TensorDensityOperator.prime_factors_at_chart, permuted_density_operator]
    have h := sum_root_unity_smul (M := Fin s → L) hζ
      (fun j => triple_transform u (x ((π ^ j) i)) • g ((π ^ j) i))
    simp only [pow_zero, Equiv.Perm.one_apply, smul_smul] at h ⊢
    exact h

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
