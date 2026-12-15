module
public import P.PrimeCurveCondition_M60503
public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

private theorem padic_pow_dvd_iff_le_valuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem two_valuation_of_seventeen_twenty_eight : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem three_valuation_of_seventeen_twenty_eight : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem prime_curve_condition_at_two (h₁ : reduction_invariant_condition) (h₂ : reduction_exponent_condition) (h₃ : curve_local_bound)
    (h₄ : reduction_model_condition) (h₅ : reduction_discriminant_condition) {κ : SzpiroCase}
    (hκ : ∀ n, κ ≠ .h_arg_4673 n) : prime_curve_condition_1 2 κ (κ.reduction_multiplicity + 8) := by
  cases κ with
  | h_arg_4673 n => exact absurd rfl (hκ n)
  | h_arg_11857 => exact h₁.1
  | h_arg_12436 => exact h₂.1
  | h_arg_4618 => exact h₁.2.1
  | h_arg_5960 n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | h_arg_2413 => exact h₁.2.2
  | h_arg_3775 => exact h₂.2
  | h_arg_14552 => exact h₃.2

theorem prime_curve_condition_at_three (h₁ : local_prime_model_condition) (h₂ : prime_curve_reduction_condition) (h₃ : reduction_order_condition)
    {κ : SzpiroCase} (hκ : ∀ n, κ ≠ .h_arg_4673 n) :
    prime_curve_condition_1 3 κ (κ.reduction_multiplicity + 5) := by
  cases κ with
  | h_arg_4673 n => exact absurd rfl (hκ n)
  | h_arg_11857 => exact h₁.1
  | h_arg_12436 => exact h₁.2.1
  | h_arg_4618 => exact h₁.2.2
  | h_arg_5960 n => exact h₃ n
  | h_arg_2413 => exact h₂.1
  | h_arg_3775 => exact h₂.2.1
  | h_arg_14552 => exact h₂.2.2

theorem prime_curve_bound_of_small_prime_cases (h_arg_5375 : reduction_prime_condition) (h_loc_14658 : curve_prime_divisibility_condition)
    (polynomial_degree_bound_of_dimension_and_order : ∀ κ : SzpiroCase, (∀ n, κ ≠ .h_arg_4673 n) → prime_curve_condition_1 2 κ (κ.reduction_multiplicity + 8))
    (h_loc_10113 : ∀ κ : SzpiroCase, (∀ n, κ ≠ .h_arg_4673 n) →
      prime_curve_condition_1 3 κ (κ.reduction_multiplicity + 5)) : discr_valuation_bounds_of_reduction_type := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := h_arg_5375 p W κ hW hκ
  refine ⟨hc, (padic_pow_dvd_iff_le_valuation hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (padic_pow_dvd_iff_le_valuation hΔ _).2 (polynomial_degree_bound_of_dimension_and_order κ hκ W hW)
    rw [two_valuation_of_seventeen_twenty_eight]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (padic_pow_dvd_iff_le_valuation hΔ _).2 (h_loc_10113 κ hκ W hW)
    rw [three_valuation_of_seventeen_twenty_eight]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (h_loc_14658 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem exists_reduction_exponent (h₁ : padic_curve_condition_2) (h₂ : padic_curve_invariant_condition) (h₃ : padic_curve_coefficient_condition)
    (h₄ : padic_curve_congruence_condition) (h₅ : padic_curve_compatibility) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : SzpiroCase} (ho : HasCoefficientOrders_1 W 1 1 1 1 1)
    (hW : has_reduction_type W κ) (hκ : ∀ n, κ ≠ .h_arg_4673 n) :
    ∃ m, padic_model_condition W m ∧ m + 1 ≤ min 4 κ.reduction_multiplicity := by
  cases κ with
  | h_arg_4673 n => exact absurd rfl (hκ n)
  | h_arg_11857 => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | h_arg_12436 => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | h_arg_4618 => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | h_arg_5960 n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [SzpiroCase.reduction_multiplicity])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | h_arg_2413 => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | h_arg_3775 => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | h_arg_14552 => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem prime_curve_criterion_of_cases (h_arg_3926 : local_curve_condition_3) (h_le_5208 : add_mem_nonsingular_points_of_norm_condition → prime_coefficient_condition_1)
    (h₁ : padic_curve_condition_2) (h₂ : padic_curve_invariant_condition) (h₃ : padic_curve_coefficient_condition) (h₄ : padic_curve_congruence_condition)
    (h₅ : padic_curve_compatibility) : sharp_szpiro_bound := by
  intro h_arg_3259 h_loc_8475 p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := h_arg_3926 p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := exists_reduction_exponent h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := h_le_5208 h_loc_8475 p (C • W) m ho hm
  rw [h_arg_3259 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem local_curve_bound_of_auxiliary_conditions (h_loc_21843 : local_discriminant_condition_4) (h_le_3460 : prime_valuation_condition_5)
    (h_loc_10044 : serre_uniformity_4 → local_exponent_condition) : sharp_szpiro_uniform_condition := by
  intro h_arg_3259 h_arg_8501 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [h_loc_21843 p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := h_le_3460 p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := h_loc_10044 h_arg_8501 p (C • W) hC
  rw [h_arg_3259 p W C] at h
  have wed_100 : ¬ n + 1 ≤ (C • W).b₈.valuation := fun wed_100 =>
    hn' (((padic_pow_dvd_iff_le_valuation hC.2.2.2.2 _).2 wed_100).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end Corollaries_1
