module
public import P.SymmetricMatrixOfUpperEntries_M99317
public import P.ThetaPoissonSummation_M21560
public import P.PeriodTransformMatrixMemSymplecticGrou_M61820
public import P.SummableNormThetaDerivative_M50379

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem tsum_fin_cons {f : (Fin (g + 1) → ℤ) → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' n' : Fin g → ℤ, ∑' m : ℤ, f (Fin.cons m n') := by
  let e : (Fin g → ℤ) × ℤ ≃ (Fin (g + 1) → ℤ) := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
  rw [← e.tsum_eq]
  exact (e.summable_iff.mpr hf).tsum_prod

private theorem quadratic_form_fin_succ (M : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ M *ᵥ x = x 0 * M 0 0 * x 0 + x 0 * ∑ k : Fin g, M 0 k.succ * x k.succ +
      ∑ k : Fin g, x k.succ * M k.succ 0 * x 0 + ∑ k : Fin g, x k.succ * ∑ l : Fin g, M k.succ l.succ * x l.succ := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

private theorem dot_product_fin_succ (x z : Fin (g + 1) → ℂ) :
    x ⬝ᵥ z = x 0 * z 0 + ∑ k : Fin g, x k.succ * z k.succ := by
  simp only [dotProduct, Fin.sum_univ_succ]

private theorem quadratic_form_split_first {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm)
    (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ τ *ᵥ x = τ 0 0 * x 0 ^ 2 + 2 * x 0 * ∑ k : Fin g, τ 0 k.succ * x k.succ +
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ := by
  have h : ∑ k : Fin g, x k.succ * τ k.succ 0 * x 0 = x 0 * ∑ k : Fin g, τ 0 k.succ * x k.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hτ.apply 0 k.succ]; ring
  rw [quadratic_form_fin_succ, h]
  ring

private theorem quadratic_form_complete_square_1 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm)
    (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ period_matrix_first_pivot_transform τ *ᵥ x = -x 0 ^ 2 / τ 0 0 + 2 * x 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 +
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ -
        (∑ k : Fin g, τ 0 k.succ * x k.succ) ^ 2 / τ 0 0 := by
  rw [quadratic_form_fin_succ]
  simp only [period_matrix_first_pivot_transform, of_apply, ↓reduceIte, Fin.succ_ne_zero]
  have h1 : ∑ k : Fin g, τ 0 k.succ / τ 0 0 * x k.succ = (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin g, x k.succ * (τ k.succ 0 / τ 0 0) * x 0 =
      x 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [hτ.apply 0 k.succ]; ring
  have h3 : ∑ k : Fin g, x k.succ * ∑ l : Fin g, (τ k.succ l.succ - τ k.succ 0 * τ 0 l.succ / τ 0 0) * x l.succ =
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ -
        (∑ k : Fin g, τ 0 k.succ * x k.succ) ^ 2 / τ 0 0 := by
    rw [sq, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hτ.apply 0 k.succ]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, h3]
  ring

private theorem linear_form_split_first (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (a β : Fin (g + 1) → ℝ)
    (ζ x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ (fun j => period_coordinate_transform_1 τ ζ j + Function.update β 0 (a 0) j) =
      x 0 * (ζ 0 / τ 0 0 + a 0) + ∑ k : Fin g, x k.succ * (ζ k.succ + β k.succ) -
        ζ 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
  rw [dot_product_fin_succ]
  simp only [period_coordinate_transform_1, ↓reduceIte, Fin.succ_ne_zero, Function.update_self, ne_eq, not_false_eq_true,
    Function.update_of_ne]
  have h : ∑ k : Fin g, x k.succ * (ζ k.succ - ζ 0 * τ 0 k.succ / τ 0 0 + β k.succ) =
      ∑ k : Fin g, x k.succ * (ζ k.succ + β k.succ) - ζ 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

theorem theta_exponential_factorization {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ)
    (a β : Fin (g + 1) → ℝ) (ζ : Fin (g + 1) → ℂ) :
    theta_multiderivative_term 0 τ a (fun j => ζ j + β j) =
      period_matrix_value τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) * cexp (2 * Real.pi * I * a 0 * β 0) *
        theta_multiderivative_term 0 (period_matrix_first_pivot_transform τ) (Function.update a 0 (-β 0))
          (fun j => period_coordinate_transform_1 τ ζ j + Function.update β 0 (a 0) j) := by
  have ht : 0 < (τ 0 0).im := by simpa using hτ.2.diag_pos (i := 0)
  have exc_101 : τ 0 0 ≠ 0 := fun h => by simp [h] at ht
  have hτ' : Siegel_1 (period_matrix_first_pivot_transform τ) := by
    rw [← symplectic_factor_eq_period_transform exc_101]
    exact siegel_symplectic_action period_transform_matrix_mem_symplectic_group hτ
  have hL := (summable_norm_theta_derivative 0 hτ a fun j => ζ j + β j).of_norm
  have hR := (summable_norm_theta_derivative 0 hτ' (Function.update a 0 (-β 0))
    fun j => period_coordinate_transform_1 τ ζ j + Function.update β 0 (a 0) j).of_norm
  unfold theta_multiderivative_term
  simp only [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, one_mul] at hL hR ⊢
  rw [tsum_fin_cons hL, tsum_fin_cons hR, ← tsum_mul_left]
  refine tsum_congr fun n' => ?_
  obtain ⟨S, hS⟩ : ∃ S, ∑ k : Fin g, τ 0 k.succ * ((n' k : ℂ) + a k.succ) = S := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, ∑ k : Fin g, ((n' k : ℂ) + a k.succ) *
      ∑ l : Fin g, τ k.succ l.succ * ((n' l : ℂ) + a l.succ) = Q := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L, ∑ k : Fin g, ((n' k : ℂ) + a k.succ) * (ζ k.succ + β k.succ) = L := ⟨_, rfl⟩
  have hA : ∀ m : ℤ, theta_series_lattice_term τ (fun j => ζ j + β j)
      (fun j => ((Fin.cons m n' : Fin (g + 1) → ℤ) j : ℝ) + a j) =
      cexp (Real.pi * I * Q + 2 * Real.pi * I * L) * cexp (Real.pi * I * τ 0 0 * ((m : ℂ) + a 0) ^ 2 +
        2 * Real.pi * I * ((m : ℂ) + a 0) * (S + ζ 0 + β 0)) := by
    intro m
    rw [theta_series_lattice_term, ← Complex.exp_add, quadratic_form_split_first hτ.1, dot_product_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_add, ofReal_intCast, hS, hQ, hL']
    congr 1
    ring
  have hB : ∀ m : ℤ, cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) * cexp (2 * Real.pi * I * a 0 * β 0) *
      theta_series_lattice_term (period_matrix_first_pivot_transform τ) (fun j => period_coordinate_transform_1 τ ζ j + Function.update β 0 (a 0) j)
        (fun j => ((Fin.cons m n' : Fin (g + 1) → ℤ) j : ℝ) + Function.update a 0 (-β 0) j) =
      cexp (Real.pi * I * Q + 2 * Real.pi * I * L) *
        cexp (-Real.pi * I * ((m : ℂ) - (S + ζ 0 + β 0)) ^ 2 / τ 0 0 + 2 * Real.pi * I * m * a 0) := by
    intro m
    rw [theta_series_lattice_term, quadratic_form_complete_square_1 hτ.1, linear_form_split_first]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_add, ofReal_intCast, ofReal_neg, Function.update_self, ne_eq,
      Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, hS, hQ, hL', ← Complex.exp_add]
    congr 1
    ring
  rw [tsum_congr hA, tsum_mul_left, theta_poisson_summation ht (a 0)]
  simp only [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [period_matrix_value]
  linear_combination (-I * τ 0 0) ^ (-(1 / 2 : ℂ)) * (hB m).symm

end w_arith.AbelianHeights_1
