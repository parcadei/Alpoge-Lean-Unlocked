module
public import P.WeierstrassUniformizationPoint_M60445

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

private def theta_series_lattice_term {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma theta_deformation_eq_tsum {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Der_100 g N) :
    the_102 N τ z c = ∑' n, theta_series_lattice_term N τ z c n :=
  rfl

private lemma dot_mul_vec_comm_of_symm {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma theta_summand_at_uniformization_point {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : Der_100 g N)
    (n : Fin g → ℤ) :
    theta_series_lattice_term N τ (z + weierstrass_uniformization_point τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        theta_series_lattice_term N τ z c (n + p) := by
  set period_field_value : Fin g → ℂ := fun j => (p j : ℂ)
  set centralizer_commute_image : Fin g → ℂ := fun j => (q j : ℂ)
  set quadratic_terms_le_exp_bound : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = quadratic_terms_le_exp_bound + α := rfl
  have wed_100 : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = quadratic_terms_le_exp_bound + α + period_field_value := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, quadratic_terms_le_exp_bound, α, period_field_value]
    ring
  have hz : (fun j => (z + weierstrass_uniformization_point τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ period_field_value + centralizer_commute_image := by
    funext j
    simp only [weierstrass_uniformization_point, Pi.add_apply, w, period_field_value, centralizer_commute_image]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = quadratic_terms_le_exp_bound ⬝ᵥ centralizer_commute_image := by
    simp [dotProduct, quadratic_terms_le_exp_bound, centralizer_commute_image]
  simp only [theta_series_lattice_term]
  rw [hu, wed_100, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [dot_mul_vec_comm_of_symm hτ period_field_value quadratic_terms_le_exp_bound, dot_mul_vec_comm_of_symm hτ period_field_value α]
  ring

end w_arith.AbelianHeights_1

public section

namespace w_arith.AbelianHeights_1

open Matrix Complex

theorem real_matrix_condition_1 : differential_continuity_condition_9 := by
  intro g N τ z p q c hτ
  simp only [theta_deformation_eq_tsum, theta_summand_at_uniformization_point hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (theta_series_lattice_term N τ z c)

end w_arith.AbelianHeights_1

end
