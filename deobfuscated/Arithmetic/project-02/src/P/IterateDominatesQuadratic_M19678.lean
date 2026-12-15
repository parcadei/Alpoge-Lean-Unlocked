import P.ModelLiftingPrinciples_M15797
import P.SuccSuccSqLeEx_M13837
import P.LaurentConditionOfNormalizedGapBasis_M90030
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MvPolynomialLift
open OppositeUnipotentFactorization
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem iterate_ex_add_1 (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem genus_growth_iterate_monotone {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  NatArithmetic_1.monotone_iterate_ex_1 g h

private theorem iterate_dominates_quadratic {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have h_loc_9582 := NatArithmetic_1.linear_pow_add_le_iterate_ex g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem mul_le_ex {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem seminorm_nat_cast_le (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem nth_gap_lt_twice_genus {C : FixedPairDecomposition A g} (hC : C.theta_value_entry_nonvanishing) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.card_mul_error_le) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.card_mul_error_le ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.card_mul_error_le) = Finset.range (2 * g) \ C.card_mul_error_le := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem polynomial_bound_of_small_coordinates (log_exp_condition : dedekind_domain_arithmetic_condition_2) (base_condition_24 : integral_polynomial_family_condition_1) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : FixedPairDecomposition A g} {t : A} (ht : (small g : A) * t = 1) (h_arg_4450 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) (h_loc_10489 : Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have exists_bihomogeneous_coordinates := log_exp_condition A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have h_lt_1280 : 6 ≤ s := hs ▸ (iterate_dominates_quadratic (by omega)).2.2
  have h_le_3784 : 4 * g + 2 ≤ s := hs ▸ (iterate_dominates_quadratic (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, has_normalized_inverse_data ν k y → k ≤ k' → has_normalized_inverse_data ν k' y := fun y k k' h hk =>
    (exists_bihomogeneous_coordinates.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, has_normalized_inverse_data ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact genus_growth_iterate_monotone (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h_loc_5629 : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), has_normalized_inverse_data ν (2 * s) (b h • C.f h) := fun h _ =>
    (exists_bihomogeneous_coordinates.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := exists_bihomogeneous_coordinates.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    h_loc_5629
  have pairing_neg_left : has_normalized_inverse_data ν (ex^[100 * g + 41] g) (C.fif_100 b) := by
    have h2 := exists_bihomogeneous_coordinates.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := mul_le_ex (by omega)
  have hdvd : 2 * g ∣ small g := by
    have eval2_smul_of_is_homogeneous : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [eval2_smul_of_is_homogeneous]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have prime_condition_of_integral_matrix : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have det_eq_weight_two_minor := iterate_dominates_quadratic (g := g) (k := 100 * g + 41) (by omega)
  have h_loc_19435 : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have h_loc_18716 := NatArithmetic_1.small_bound_le_pow_iterate g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (seminorm_nat_cast_le ν hν k) h_arg_4450 (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (genus_growth_iterate_monotone (by omega))
  intro j hj
  have exists_bounded_automorphy_factor_1 : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact genus_growth_iterate_monotone (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : has_normalized_inverse_data ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) exists_bounded_automorphy_factor_1
  have := base_condition_24 A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.fif_100 b) (C.f j) Φ (by omega) (by omega)
    prime_condition_of_integral_matrix hν h_loc_19435 hΦ h_loc_10489 pairing_neg_left hz
  rwa [iterate_ex_add_1, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem normalized_gap_basis_estimate (log_exp_condition : dedekind_domain_arithmetic_condition_2) (base_condition_24 : integral_polynomial_family_condition_1)
    (base_condition_16 : integral_polynomial_condition_67) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : FixedPairDecomposition A g}
    (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) {t : A} (ht : (small g : A) * t = 1) (h_arg_4450 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) (h_loc_10489 : Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.OrderedFamilyIso C' 1 Φ) {w : A} (hw : C.laurent_finite_functional Φ C'.card_mul_error_le * w = 1) (h_arg_5930 : ν w ≤ 2) :
    ν C'.exists_section_derivative_matrix ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have exists_bihomogeneous_coordinates := log_exp_condition A ν hν
  have h_loc_7081 := polynomial_bound_of_small_coordinates log_exp_condition base_condition_24 ν hν hg ht h_arg_4450 b hb hf hΦ h_loc_10489
  have hs := iterate_dominates_quadratic (g := g) (k := 100 * g + 47) (by omega)
  have h_le_6144 : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    h_arg_5930.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨h_loc_16427, h_loc_2086⟩ := base_condition_16 A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw h_le_6144 h_loc_7081
  rw [iterate_ex_add_1] at h_loc_16427 h_loc_2086
  refine ⟨h_loc_2086.trans (pow_le_pow_right₀ (by norm_num) (genus_growth_iterate_monotone (by omega))), fun j hj n hn => ?_⟩
  have h_loc_9611 := iterate_dominates_quadratic (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast h_loc_9611.2.1)
  have := (exists_bihomogeneous_coordinates.2.1 _ _ (h_loc_16427 j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact genus_growth_iterate_monotone (by omega)

theorem gap_basis_coefficient_bound (log_exp_condition : dedekind_domain_arithmetic_condition_2) (base_condition_24 : integral_polynomial_family_condition_1)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : FixedPairDecomposition A g}
    (hC : C.theta_value_entry_nonvanishing) {t : A} (ht : (small g : A) * t = 1) (h_arg_4450 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) (h_loc_10489 : Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.laurent_finite_functional Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have exists_bihomogeneous_coordinates := log_exp_condition A ν hν
  have h_loc_7081 := polynomial_bound_of_small_coordinates log_exp_condition base_condition_24 ν hν hg ht h_arg_4450 b hb hf hΦ h_loc_10489
  have hs := iterate_dominates_quadratic (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := nth_gap_lt_twice_genus hC a.2
    have := (exists_bihomogeneous_coordinates.2.1 (ex^[100 * g + 47] g) _ (h_loc_7081 (Nat.nth (· ∉ C.card_mul_error_le) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have dif_105 := (exists_bihomogeneous_coordinates.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold FixedPairDecomposition.laurent_finite_functional
  refine dif_105.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact genus_growth_iterate_monotone (by omega)

end Norms

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.MvPolynomialLift
