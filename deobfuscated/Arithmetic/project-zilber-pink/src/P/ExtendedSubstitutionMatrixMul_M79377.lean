import P.DominatedFunctional_M79335

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module w_arith.One

namespace height_approximation_of_finite_place_restriction

variable {k : Type} [Field k] {d s : ℕ}


theorem smul_matrix_product_row_eq_sum (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem matrix_product_entry_div_eq_sum {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem extended_substitution_matrix_mul (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    extended_substitution t ((C * v) b) f = ∑ b', C b b' * extended_substitution t (v b') f := by
  simp only [extended_substitution, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem finite_place_restriction_of_embedding_power {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : finite_place_restriction) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : DominatedFunctional (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : height_one_prime_extension_condition P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : DominatedFunctional (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end height_approximation_of_finite_place_restriction

open height_approximation_of_finite_place_restriction in
theorem absolute_value_condition_holds_11 : height_approximation_of_finite_place_restriction := by
  intro h_loc_11122 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ local_log_height W w P m C hG h_le_3359 hW hψ h_loc_12504
  obtain ⟨-, -, -, -, h_loc_16116, h_loc_8905⟩ := hG
  have hentry : ∀ b a, P a (finsum_over_fiber_eq_base_add_ite x₀ ((C * v) b)) ≤ Real.exp (local_log_height (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, nonvanishing_on_closed_ball_of_frequently⟩ := h_loc_12504 b
    refine h_le_3359 (P a) w ((C * v) b) c e (finite_place_restriction_of_embedding_power hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_loc_16116 fun b' => t * C b b'
      exact ⟨γ, by rwa [smul_matrix_product_row_eq_sum]⟩
    · intro f hf eq_zero_of_rat_mul_integral
      obtain ⟨l, hxl, hVl⟩ := h_loc_8905 f hf eq_zero_of_rat_mul_integral
      have h1 : (C * V) b l / x l = extended_substitution (projective_coefficient_polynomial k d x₀) ((C * v) b) f := by
        rw [matrix_product_entry_div_eq_sum, extended_substitution_matrix_mul]
        simp only [hVl]
      have h2 := nonvanishing_on_closed_ball_of_frequently l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_loc_11122 L W.val s (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ ((C * v) b)))
    (fun a => (Real.exp (local_log_height (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (finsum_over_fiber_eq_base_add_ite x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end w_arith.RelativeForm_1
