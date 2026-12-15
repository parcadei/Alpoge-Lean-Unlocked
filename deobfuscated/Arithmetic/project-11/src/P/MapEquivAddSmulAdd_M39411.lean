import P.PolynomialSpecializationProperty_M84950
import P.MapAddSmulRename_M79326
import P.EffectiveFormBoundMono_M66836

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.polynomial_degree_of_height_and_field_conditions
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial Height w_arith.V.EffectiveForm_1
open Fintype (card)

def extend_rational_coordinates {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def extend_polynomial_family_1 {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def directional_evaluations {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => map_of_equiv_add_smul y (v a) P / aeval y P

def rational_grid_index (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem map_equiv_add_smul_add {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    map_of_equiv_add_smul e v (p + q) = map_of_equiv_add_smul e v p + map_of_equiv_add_smul e v q := by
  simp [map_of_equiv_add_smul, mul_add, Finset.sum_add_distrib]

theorem map_add_smul_sub {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    map_of_equiv_add_smul e (v - w) f = map_of_equiv_add_smul e v f - map_of_equiv_add_smul e w f := by
  simp [map_of_equiv_add_smul, sub_mul, Finset.sum_sub_distrib]

theorem derivation_constant_eq_zero {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : map_of_equiv_add_smul e v (C c) = 0 := by
  simp [map_of_equiv_add_smul]

theorem directional_derivative_variable_4 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : map_of_equiv_add_smul e v (X j) = v j := by
  unfold map_of_equiv_add_smul
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem dot_log_derivative {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ directional_evaluations y v P = map_of_equiv_add_smul y (∑ a, z a • v a) P / aeval y P := by
  rw [CountingFieldsBounds_1.PolynomialSums.directional_eval_sum_smul, Finset.sum_div]
  simp only [dotProduct, directional_evaluations, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem aeval_rename_some_1 (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (extend_rational_coordinates u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem directional_deriv_rename_some (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    map_of_equiv_add_smul (extend_rational_coordinates u y) w (rename some f) = map_of_equiv_add_smul y (w ∘ some) f :=
  CountingFieldsBounds_1.PolynomialSums.map_add_smul_rename (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem aeval_extended_none (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (extend_rational_coordinates u y) (extend_polynomial_family_1 ξ none) = u := by
  simp [extend_polynomial_family_1, extend_rational_coordinates]

omit [Fintype ι] in
theorem aeval_extended_family_left (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (extend_rational_coordinates u y) (extend_polynomial_family_1 ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  aeval_rename_some_1 u y (ξ i)

omit [Fintype ι] in
theorem eval_extended_family_add_parameter (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (extend_rational_coordinates u y) (extend_polynomial_family_1 ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (extend_rational_coordinates u y) (rename some (ξ i) + X none) = _
  rw [map_add, aeval_rename_some_1, aeval_X]; rfl

omit [Fintype ι] in
theorem eval_extended_family_add_one (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (extend_rational_coordinates u y) (extend_polynomial_family_1 ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (extend_rational_coordinates u y) (rename some (ξ i) + C 1) = _
  rw [map_add, aeval_rename_some_1, aeval_C, map_one]

theorem eval_extended_family_none (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    map_of_equiv_add_smul (extend_rational_coordinates u y) w (extend_polynomial_family_1 ξ none) = w none :=
  directional_derivative_variable_4 _ _ _

theorem directional_deriv_extended_left (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    map_of_equiv_add_smul (extend_rational_coordinates u y) w (extend_polynomial_family_1 ξ (some (Sum.inl i))) = map_of_equiv_add_smul y (w ∘ some) (ξ i) :=
  directional_deriv_rename_some u y w (ξ i)

theorem derivative_extended_family_shifted (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    map_of_equiv_add_smul (extend_rational_coordinates u y) w (extend_polynomial_family_1 ξ (some (Sum.inr (Sum.inl i)))) =
        map_of_equiv_add_smul y (w ∘ some) (ξ i) + w none := by
  show map_of_equiv_add_smul (extend_rational_coordinates u y) w (rename some (ξ i) + X none) = _
  rw [map_equiv_add_smul_add, directional_deriv_rename_some, directional_derivative_variable_4]

theorem derivative_extended_family_right (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    map_of_equiv_add_smul (extend_rational_coordinates u y) w (extend_polynomial_family_1 ξ (some (Sum.inr (Sum.inr i)))) =
        map_of_equiv_add_smul y (w ∘ some) (ξ i) := by
  show map_of_equiv_add_smul (extend_rational_coordinates u y) w (rename some (ξ i) + C 1) = _
  rw [map_equiv_add_smul_add, directional_deriv_rename_some, derivation_constant_eq_zero, add_zero]

theorem log_height_two_pow (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem eq_zero_of_padic_integral_abs_lt_one {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have exists_normalized_moment_derivative : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have has_matrix_derivative_at_ratio : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one has_matrix_derivative_at_ratio] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem padic_norm_double_le_one {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have h_loc_5346 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [h_loc_5346]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end polynomial_degree_of_height_and_field_conditions

open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial Height w_arith.V.EffectiveForm_1
open Fintype (card)

open polynomial_degree_of_height_and_field_conditions in
theorem polynomial_conversion_condition_holds : polynomial_degree_of_height_and_field_conditions := by
  intro _ h_loc_22387 h_loc_22416 A m k M ρ C ι Φ _ _ y ξ t J exists_bounded_column_map hA hk hM hξ hy blo_104 h_loc_7538 h_loc_18314
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) blo_104
  set n : ℕ := ⌈J⌉₊ with hn
  have h_mem_733 : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_loc_5194 := Real.log_two_gt_d9
  have h_lt_780 := Real.log_two_lt_d9
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right h_mem_733 (le_of_lt (lt_trans (by norm_num) h_loc_5194))]
  have h_le_5147 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h_loc_18478 : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left h_le_5147 _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, Bounded_1 (2 ^ (3 * A + 2)) (extend_polynomial_family_1 ξ o) := by
    have hX : Bounded_1 (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono h_le_5147 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    have hC : Bounded_1 (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono Nat.one_le_two_pow
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _)
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono h_loc_18478
        (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le (hξ i) _)
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hAn
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le
              (hξ i) _) hX)
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hAn
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_add_2 (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le
              (hξ i) _) hC)
  have matrix_differential_eq : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_loc_17387 : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_loc_19600 : ∀ l, logHeight₁ (extend_rational_coordinates (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [log_height_two_pow]
      nlinarith [mul_le_mul_of_nonneg_left h_lt_780.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right matrix_differential_eq (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right h_loc_17387 (by linarith))
  rcases h_loc_22416 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (extend_rational_coordinates (2 ^ n) y)
      (extend_polynomial_family_1 ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym h_loc_19600 blo_104 with h_loc_11949 | ⟨s, v, galois_compatibility_of_surjective_hom, hli, hfr⟩
  · exact Or.inl h_loc_11949
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have h_lt_112 : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) h_loc_18314
  have h_le_5827 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at h_lt_112
      exact absurd h_lt_112 (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have h_loc_6363 : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [h_loc_7538, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let h_loc_6010 : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (exists_bounded_column_map (fun l => (∑ a, x a • v a) (some l)),
      rational_grid_index (2 * R) (x ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ none)))
  have h_le_7424 : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have h_lt_496 : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast h_le_5827) galois_compatibility_of_surjective_hom
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', eva_108, hcol, noe_100, exh_100⟩ :=
      h_loc_22387 s {o // aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o) ≠ 0}
      (fun o => aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o.1))
      (fun o => directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ o.1)) (2 * J) M ρ
      (C * N) h_loc_6010 (fun o => o.2) hM hfr h_le_7424
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have h_loc_22594 : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h_ne_zero_699 : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact eva_108 (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have h_loc_7251 : exists_bounded_column_map (fun l => X₁ (some l)) = exists_bounded_column_map (fun l => X₂ (some l)) ∧
      rational_grid_index (2 * R) (x ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ none)) =
        rational_grid_index (2 * R) (x' ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have h_loc_4118 : ∀ P, (x - x') ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v P =
      map_of_equiv_add_smul (extend_rational_coordinates (2 ^ n) y) W P / aeval (extend_rational_coordinates (2 ^ n) y) P :=
    fun P => dot_log_derivative _ _ (x - x') P
  have h_lt_54 : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o) ≠ 0 →
      |x ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ o)| ≤ R ∧
      |x' ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ o)| ≤ R := by
    intro o ho
    have h := noe_100 ⟨o, ho⟩
    exact ⟨h.1.trans h_lt_54, h.2.trans h_lt_54⟩
  have h_ne_zero_308 : ∀ o, aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o) ≠ 0 →
      |map_of_equiv_add_smul (extend_rational_coordinates (2 ^ n) y) X₁ (extend_polynomial_family_1 ξ o)| ≤
          R * |aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o)| ∧
      |map_of_equiv_add_smul (extend_rational_coordinates (2 ^ n) y) X₂ (extend_polynomial_family_1 ξ o)| ≤
          R * |aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [dot_log_derivative, dot_log_derivative, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have h_loc_10335 : ∀ o, aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => exh_100 ⟨o, ho⟩ q hq
  have house_zero_2 : ∀ o, aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ o))| < 1 →
      (x - x') ⬝ᵥ directional_evaluations (extend_rational_coordinates (2 ^ n) y) v (extend_polynomial_family_1 ξ o) = 0 := by
    intro o wed_100 h_loc_18716
    have ho : aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ o) ≠ 0 := by rw [wed_100]; positivity
    have := eq_zero_of_padic_integral_abs_lt_one (fun q hq =>
        padic_norm_double_le_one hq wed_100 (h_loc_10335 o ho q hq)) h_loc_18716
    linarith
  have h_mem_119 : W none = 0 := by
    have polynomial_bound_of_arithmetic_point : aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ none) ≠ 0 := by
      rw [aeval_extended_none]; positivity
    have hb := hbd' none polynomial_bound_of_arithmetic_point
    have h_loc_8553 := CountingFieldsBounds_1.PolynomialSums.dist_lt_of_clipped_floor_eq (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val h_loc_7251.2)
    have h0 := house_zero_2 none (aeval_extended_none _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [h_loc_4118, eval_extended_family_none, aeval_extended_none] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have h_loc_20761 : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [h_loc_22594]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → map_of_equiv_add_smul y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (extend_rational_coordinates (2 ^ n) y)
        (extend_polynomial_family_1 ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [eval_extended_family_add_one, h0, zero_add]
    have hb := h_ne_zero_308 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, derivative_extended_family_right, derivative_extended_family_right, abs_one, mul_one] at hb
    have analytic_norm_bound_eq : |map_of_equiv_add_smul y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [h_loc_20761, map_add_smul_sub]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (extend_rational_coordinates (2 ^ n) y) (extend_polynomial_family_1 ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [eval_extended_family_add_parameter, h0, zero_add]
    have hz := house_zero_2 _ hvu (by
      rw [h_loc_4118, hvu, derivative_extended_family_shifted, h_mem_119, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|map_of_equiv_add_smul y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |map_of_equiv_add_smul y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [h_loc_4118, hvu, derivative_extended_family_shifted, h_mem_119, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [h_loc_22594]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, h_loc_7251.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply h_ne_zero_699
    funext o
    rcases o with _ | l
    · exact h_mem_119
    · have hl := congrFun h l
      show W (some l) = 0
      rw [h_loc_22594, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have wed_100 := aeval_extended_family_left (2 ^ n) y ξ i
      have h := h_loc_10335 (some (Sum.inl i)) (by rw [wed_100]; exact h0) q hq
      rw [h_loc_4118, wed_100, directional_deriv_extended_left] at h
      rw [show map_of_equiv_add_smul y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (map_of_equiv_add_smul y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have wed_100 := aeval_extended_family_left (2 ^ n) y ξ i
    have hb := h_ne_zero_308 (some (Sum.inl i)) (by rw [wed_100]; exact hi)
    rw [wed_100, directional_deriv_extended_left, directional_deriv_extended_left] at hb
    exact hb

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100

end
