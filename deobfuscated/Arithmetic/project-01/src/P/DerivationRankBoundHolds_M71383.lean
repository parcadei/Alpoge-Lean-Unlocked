module

public import P.NumberFieldDifferentialCondition_M52630
import P.RealMatrixCondition_M11308

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

private lemma period_lattice_vector_eq_uniformization_point {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (p q : Fin g → ℤ) :
    period_lattice_vector_3 τ M p q =
      weierstrass_uniformization_point τ (fun j => (M : ℤ) * q j) (fun j => (M : ℤ) * p j) := by
  funext j
  simp only [period_lattice_vector_3, weierstrass_uniformization_point, Pi.add_apply, Int.cast_mul, Int.cast_natCast]
  ring

private lemma theta_translate_period_lattice_vector {g M : ℕ} (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (u : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : Der_100 g M) :
    the_102 M τ (u + period_lattice_vector_3 τ M p q) c =
      exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
            τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
          2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)) *
        the_102 M τ u c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [period_lattice_vector_eq_uniformization_point, real_matrix_condition_1 g M τ u _ _ c hτ]
  congr 1
  set k : ℤ := ∑ j, ((c.1 j : ℕ) : ℤ) * p j - ∑ j, q j * ((c.2 j : ℕ) : ℤ) with hk
  have h₁ : ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ fun j => u j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u) + ∑ j, (q j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h₂ : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (p j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  conv_rhs => rw [← mul_one (exp _), ← exp_int_mul_two_pi_mul_I k]
  rw [← exp_add, h₁, h₂, hk]
  congr 1
  push_cast
  ring

end w_arith.AbelianHeights_1

end

public section

namespace w_arith.AbelianHeights_1

open Matrix Complex

theorem derivation_rank_bound_holds : derivation_rank_bound := by
  intro g M τ σ ε hM hτ u p q
  refine ⟨exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
      2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)), exp_ne_zero _, ?_⟩
  funext c
  simp only [twisted_theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [theta_translate_period_lattice_vector hM hτ.1, mul_left_comm]

end w_arith.AbelianHeights_1

end
