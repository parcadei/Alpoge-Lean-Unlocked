module

public import P.PolynomialSizeBounds_M51912

public section

namespace w_arith.V.EffectiveForm_1
open NumberField

namespace iterate_field_degree_condition

theorem uniform_parameter_bounds_mono_1 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : uniform_parameter_bounds d ι κ n s k J₀ Q) (blo_104 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : uniform_parameter_bounds d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 abv_100 h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 blo_104).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 abv_100 h7

theorem base_bound_prime_power_window (B blockSize_1 : ℕ → ℕ) : Num_100 (baseBound_1 B blockSize_1) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold baseBound_1
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem block_product_le_base_bound (B blockSize_1 : ℕ → ℕ) (k : ℕ) :
    (B (blockSize_1 k) + 1) * (blockSize_1 k + 1) ≤ baseBound_1 B blockSize_1 k := by
  unfold baseBound_1
  exact (Finset.single_le_sum (f := fun j => (B (blockSize_1 j) + 1) * (blockSize_1 j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end iterate_field_degree_condition

open iterate_field_degree_condition in
theorem section_field_1 : iterate_field_degree_condition := by
  intro B blockSize_1 hB hO
  refine ⟨base_bound_prime_power_window B blockSize_1, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 abv_100
  have hk : k * k ≤ blockSize_1 k := by simpa [sq] using hO.1 k
  have h_le_515 : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSize_1 k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := block_product_le_base_bound B blockSize_1 k
  have blo_104 : B (blockSize_1 k) ≤ baseBound_1 B blockSize_1 k := le_trans (by nlinarith) hT
  have hQ : (B (blockSize_1 k) + 1) * blockSize_1 k ≤ baseBound_1 B blockSize_1 k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact uniform_parameter_bounds_mono_1 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 abv_100 (hC.mono blo_104 le_rfl)) le_rfl hQ

end w_arith.V.EffectiveForm_1
