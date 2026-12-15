import P.RationalAdjointSpanCongr_M39249
noncomputable section
namespace w_arith.EffectiveForm_1
open scoped Classical

namespace LogAbsoluteValue
variable {P : Type} [Pol_100 P] {V : P → Type}

theorem even_four_point_reindex (hm : RationalSpanRules) {P' : Type} [Pol_100 P'] {ρ : P' → P} {f : ∀ π, supported_on (V π) → ℝ} (h : EvenFourPointInequality V f)
    (hρ : SublatticeShiftAndTailConditions ρ) : EvenFourPointInequality (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := exists_positive_log_representation h
  exact even_four_point_of_log_representation (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem even_four_point_log (hm : RationalSpanRules) {f : ∀ π, supported_on (V π) → ℝ} (hf : Mat_100 V f) :
    EvenFourPointInequality V fun π τ => Real.log (f π τ) := by
  refine even_four_point_of_log_representation (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => max_mul_inv_max_inv_pos _) fun π τ => ?_
  rw [log_max_mul_inv_max_inv _ (rational_adjoint_span_nonneg hf π τ)]
  simp

theorem even_four_point_zero (hm : RationalSpanRules) : EvenFourPointInequality V fun _ _ => 0 :=
  even_four_point_of_log_representation (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem even_four_point_add (hm : RationalSpanRules) {f₁ f₂ : ∀ π, supported_on (V π) → ℝ} (h₁ : EvenFourPointInequality V f₁) (h₂ : EvenFourPointInequality V f₂) :
    EvenFourPointInequality V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := exists_positive_log_representation h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := exists_positive_log_representation h₂
  refine even_four_point_of_log_representation (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem even_four_point_neg (hm : RationalSpanRules) {f : ∀ π, supported_on (V π) → ℝ} (h : EvenFourPointInequality V f) : EvenFourPointInequality V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := exists_positive_log_representation h
  refine even_four_point_of_log_representation t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem even_four_point_rational_smul (hm : RationalSpanRules) {f : ∀ π, supported_on (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : EvenFourPointInequality V f)
    (hc : SublatticeShiftAndTailConditions c) (hn : SublatticeShiftAndTailConditions n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    EvenFourPointInequality V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := exists_positive_log_representation h
  have is_term_binary_apply : SublatticeShiftAndTailConditions fun π => (n π : ℝ) * c π := hn.derivation_valuation_bound_mono.bounded_sum_absolute_value_mul hc
  refine even_four_point_of_log_representation (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).fg_adjoin_and_is_transcendence_basis
    (hm.mul (hm.pow hg is_term_binary_apply.bounded_sum_nat_ceil) (hm.pow (hm.inv hg) is_term_binary_apply.exi_106.bounded_sum_nat_ceil))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨form_nonneg_of_mem, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero form_nonneg_of_mem (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem even_four_point_max (hm : RationalSpanRules) {f₁ f₂ : ∀ π, supported_on (V π) → ℝ} (h₁ : EvenFourPointInequality V f₁) (h₂ : EvenFourPointInequality V f₂) :
    EvenFourPointInequality V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := exists_positive_log_representation h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := exists_positive_log_representation h₂
  refine even_four_point_of_log_representation (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [log_max _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem even_four_point_iinf (ha : PolynomialPullbackAxioms) (hm : RationalSpanRules) {I : P → Type} {f : ∀ π, supported_on (V π) → I π → ℝ} (hI : subgroup_growth_condition I)
    (hf : EvenFourPointInequality (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : EvenFourPointInequality V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := exists_positive_log_representation hf
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := t.exists_uniform_eventual_bound
  have matrix_family_bounded_sum : SublatticeShiftAndTailConditions fun π => (c π + 1).factorial := (scaled_matrix_product_expansion.add (.const 1)).counting_profile_condition_factorial
  have hq : SublatticeShiftAndTailConditions fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (matrix_family_bounded_sum.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id')).hol_100
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.bounded_sum_sigma_lift i))).2.1
  have hE : Mat_100 V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((SublatticeShiftAndTailConditions.const 1).hei_100 fun π => by split_ifs <;> simp))
  refine even_four_point_of_log_representation (n := fun π => (c π + 1).factorial - 1) matrix_family_bounded_sum.fg_adjoin_and_is_transcendence_basis (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
  · by_cases h0 : IsEmpty (I π)
    · refine lt_max_of_lt_right ?_
      rw [if_pos h0]
      simp
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite
        (f := fun i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)))
      exact lt_max_of_lt_left (e₀ ▸ pow_pos (p ⟨π, i₀⟩ τ) _)
  · have hM : (((c π + 1).factorial - 1 : ℕ) : ℝ) + 1 = ((c π + 1).factorial : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.factorial_pos _)]
    rw [hM]
    by_cases h0 : IsEmpty (I π)
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, if_pos h0, mul_zero, Nat.cast_one, τ.v.map_one,
        max_eq_right zero_le_one, Real.log_one]
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      have hlo_121 : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have embed_doubled_index : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← embed_doubled_index, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, inf_log_eq_log_inf _ hlo_121, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (hlo_121 i).le)]

end LogAbsoluteValue

open LogAbsoluteValue in
theorem absolute_value_log_bound : intermediate_abs_condition := by
  intro ha hm
  refine
    { pull := fun h t => even_four_point_reindex hm h t
      log := fun hf => even_four_point_log hm hf
      zero := even_four_point_zero hm
      add := fun h₁ h₂ => even_four_point_add hm h₁ h₂
      sub := fun h₁ h₂ => even_four_point_inequality_congr (even_four_point_add hm h₁ (even_four_point_neg hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => even_four_point_neg hm h
      smul := fun n h hc hn hi => even_four_point_rational_smul hm n h hc hn hi
      max := fun h₁ h₂ => even_four_point_max hm h₁ h₂
      min := fun h₁ h₂ => even_four_point_inequality_congr (even_four_point_neg hm (even_four_point_max hm (even_four_point_neg hm h₁) (even_four_point_neg hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact even_four_point_iinf ha hm hI (hf (Σ π, I π) Sigma.fst (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id') Sigma.snd)

end w_arith.EffectiveForm_1
