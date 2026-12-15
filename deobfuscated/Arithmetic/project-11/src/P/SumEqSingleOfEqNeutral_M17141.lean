import P.ModelLiftingPrinciples_M62208
import P.ValuationLeOneOfIsIntegral_M28886
import P.EffectiveFormBoundMono_M73501

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.absolute_value_extension_reduction
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial w_arith.V.AlgebraicSpecialization_1.PolynomialNorms

theorem sum_eq_single_of_eq_neutral {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem variable_meromorphic_bound {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : variables_and_bounded_linear_forms B 1 ξ)
    (a : Fin d) :
    bounded_polynomial_representation_1 B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [sum_eq_single_of_eq_neutral] at hd

theorem sub_variables_meromorphic_bound {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : variables_and_bounded_linear_forms B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : bounded_polynomial_representation_1 B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sum_eq_single_of_eq_neutral] at hd
  exact hd

theorem padic_norm_mul_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have wed_100 : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.absolute_value_extension_reduction

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 _root_.NumberField MvPolynomial w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
  CountingFieldsBounds_1.Tow_100.absolute_value_extension_reduction

theorem local_absolute_value_estimate_3 : absolute_value_extension_reduction := by
  intro exists_finsupp_finite_place_exponents radical inertia_action_of_finite_order strict B d m F Φ _ _ τ z R e v a ξ h_loc_15222 hDL hinj hint h_loc_1568 he wed_100 h_loc_4218
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at wed_100
  have h_mem_1336 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h_mem_1336]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos h_loc_15222
  have h_loc_20404 : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨h_le_4971, nhds_within_eq_of_generation_bounds, hw, -⟩ := exists_finsupp_finite_place_exponents F
  apply NumberFieldIdeals_1.polynomial_valuation_bound.integral_of_finite_places_le_one_2
  intro w
  obtain ⟨hn, com_102, -, -⟩ := hw w
  obtain ⟨p, hlo_148⟩ : ∃ p, h_le_4971 w = p := ⟨_, rfl⟩
  rw [hlo_148] at com_102
  have := Fact.mk p.2
  have h_le_6503 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using NumberFieldIdeals_1.polynomial_valuation_bound.abs_rat_le_one_of_not_dvd_den (F := F) com_102
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (inertia_action_of_finite_order B hB0).2 F w.1 hw1
    have h_loc_14555 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w := com_102
    have hΛ : ∀ i, w.1 (map_of_equiv_add_smul (exists_sum_mul_of_mem_gen z) (coordinate_factor z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w * w.1 (aeval (exists_sum_mul_of_mem_gen z) (ξ i)) := by
      intro i
      rw [he, wed_100]
      have h := h_loc_4218 i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.padic_norm_directional_eval_bound w.1 h_loc_14555 e v (ξ i) zero_le_one h
    have hs := absolute_value_extension_reduction.variable_meromorphic_bound hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact NumberFieldIdeals_1.polynomial_valuation_bound.valuation_le_one_of_is_integral (hint a) w)
    rw [one_mul, CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.directional_map_variable, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.factorial_pow_dvd_factorial_mul B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_le_6503 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have projection_intertwines_matrix : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_loc_6042 : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using NumberFieldIdeals_1.polynomial_valuation_bound.place_lt_one_of_padic_norm_lt_one (F := F) com_102 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have szp_100 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h_mem_1336]
    obtain ⟨hn', h_loc_15598, -, -⟩ := hw w'
    have hq' : h_le_4971 w' = p := by
      by_contra eva_108
      have := Fact.mk (h_le_4971 w').2
      have h1 := h_loc_15598 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => eva_108 (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h_loc_15598
    have form_nonneg_of_mem : nhds_within_eq_of_generation_bounds w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w' := h_loc_15598
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h_loc_11524 : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_loc_6042 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk h_loc_21313 =>
      h_loc_11524 k (Nat.dvd_factorial hk h_loc_21313)
    have pol_110 : SublatticeShiftAndTailConditions w'.1 B 1 := by
      have hT := (inertia_action_of_finite_order B hB0).2 F w'.1 hw1
      rwa [h_loc_11524 _ (Nat.factorial_dvd_factorial h_loc_20404)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ nhds_within_eq_of_generation_bounds w' with h_arg_9361
    have h_le_3902 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (map_of_equiv_add_smul (exists_sum_mul_of_mem_gen z) (coordinate_factor z β) (ξ i)) ≤
        Λ * w'.1 (aeval (exists_sum_mul_of_mem_gen z) (ξ i)) := by
      intro i
      rw [he, wed_100]
      have h := h_loc_4218 i p p.2
      refine CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.padic_norm_directional_eval_bound w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := absolute_value_extension_reduction.sub_variables_meromorphic_bound hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ pol_110 hinj
          h_le_3902.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.differential_variable_sub, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.generator_coordinate_is_integral z hint i
        rwa [he] at h
      have h := NumberFieldIdeals_1.polynomial_valuation_bound.valuation_le_one_of_is_integral hc w'
      rw [h_loc_15598] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) form_nonneg_of_mem).1 h
    have h_loc_21795 : ∀ i, w'.1 (coordinate_factor z β i) ≤ 1 := by
      intro i
      rw [wed_100]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h_loc_18471 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := h_loc_4218 j p p.2
        rw [hj, CountingFieldsBounds_1.PolynomialNorms.archimedean_place_bound.directional_map_variable, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (absolute_value_extension_reduction.padic_norm_mul_le_one (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_loc_18471)
    have tangent_size_one_of_height_axioms : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) form_nonneg_of_mem
    have hlt := strict F w'.1 d Λ z β hw1 tangent_size_one_of_height_axioms
        (fun k hk entry_bound_and_exists_pullback => hunit k hk ((entry_bound_and_exists_pullback.trans h_loc_15222).trans h_loc_20404))
      (fun b => NumberFieldIdeals_1.polynomial_valuation_bound.valuation_le_one_of_is_integral (hint b) w') h_loc_21795 hdiff a
    have h_loc_9804 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h_loc_15598 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h_arg_9361]
      simpa using h
    rw [map_mul, h_loc_9804]
    exact (inv_mul_lt_iff₀ h_le_3902).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R h_loc_1568 p.2 projection_intertwines_matrix szp_100 w hwp
  rw [← h_mem_1336] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h_le_6503 _)).trans hle

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
