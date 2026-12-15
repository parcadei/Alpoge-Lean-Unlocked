import P.ModelLiftingPrinciples_M62208
import P.AevalCompAlgHom_M97179

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 w_arith.V.AlgebraicSpecialization_1.PolynomialNorms

namespace place_bound_of_sum_norm_and_extension

theorem aeval_linear_form {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem directional_map_const_mul {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    map_of_equiv_add_smul e v (MvPolynomial.C k * f) = (k : A) * map_of_equiv_add_smul e v f := by
  unfold map_of_equiv_add_smul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem directional_derivative_linear_form {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    map_of_equiv_add_smul y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.directional_eval_sum_smul]
  simp only [directional_map_const_mul, CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.directional_map_variable]

theorem sum_eq_fiber_card_sum {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_kronecker_mul {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end place_bound_of_sum_norm_and_extension

open place_bound_of_sum_norm_and_extension in
theorem local_absolute_value_bound_9 : place_bound_of_sum_norm_and_extension := by
  intro inertia_action_of_finite_order archimedean_polynomial_bound integral_polynomial_norm_bound h_arg_13593 B c d n m Φ π z ξ hnB hc dif_105 hz hd v wed_100
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have h_lt_849 : 0 < B := by omega
  have h_loc_13761 : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero h_loc_13761.ne' (pow_ne_zero _ h_lt_849.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_loc_11640 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, symplectic_comparison_of_auxiliary_bounds, hinj, hsplit⟩ := integral_polynomial_norm_bound (z 0) d h_loc_11640 hd
  obtain ⟨zc, bounded_integral_weighted_coeff⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (symplectic_comparison_of_auxiliary_bounds a) := ⟨_, rfl⟩
  have h_loc_20984 : ∀ a, zc a = τ (symplectic_comparison_of_auxiliary_bounds a) := fun a => by rw [bounded_integral_weighted_coeff]
  have h_le_4260 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_mem_2499 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_mem_2499, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_loc_20984]
  have h_mem_1250 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_le_4260]
    exact CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.eval_prod_linear_factors_1 zc a
  have h_ne_zero_473 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.exists_root_of_linear_product
    rw [← h_le_4260, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h_loc_3846 using h_ne_zero_473
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_mem_1250 a)
  choose analytic_bound_of_sum h_loc_6251 using hcz
  have h_inj_115 : Function.Injective zc := by rw [bounded_integral_weighted_coeff]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective analytic_bound_of_sum := fun a a' h => h_inj_115 (by rw [← h_loc_6251, ← h_loc_6251, h])
    simpa using Fintype.card_le_of_injective analytic_bound_of_sum this
  have h_loc_15222 : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible h_loc_11640).separable
  obtain ⟨R, hR⟩ := archimedean_polynomial_bound d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h_loc_16040 : coordinate_factor zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_le_4260
  have h_loc_1539 : exists_sum_mul_of_mem_gen zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [exists_sum_mul_of_mem_gen]
    rw [← h_le_4260, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_loc_16057 : exists_sum_mul_of_mem_gen symplectic_comparison_of_auxiliary_bounds = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [exists_sum_mul_of_mem_gen]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_loc_10657 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h_loc_3846]
  set w := NormedField.toAbsoluteValue ℂ with h_arg_5646
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_loc_3113 : SublatticeShiftAndTailConditions w B (1 / B) := (inertia_action_of_finite_order B h_lt_849).1
  set Λ : ℝ := 1 / c with h_arg_9361
  have hΛ : 0 ≤ Λ := by positivity
  have h_lt_352 : Λ < 1 := by rw [h_arg_9361, div_lt_one (by linarith)]; exact hcR
  have hlo_102 : ∀ i, w (map_of_equiv_add_smul (exists_sum_mul_of_mem_gen zc) (coordinate_factor zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (exists_sum_mul_of_mem_gen zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := wed_100 i
    have e₁ : map_of_equiv_add_smul (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((map_of_equiv_add_smul (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.map_directional_derivative (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.aeval_comp_alg_hom (Rat.castHom ℂ) _ (ξ i)
    rw [h_loc_1539, h_loc_16040, e₁, e₂, hw, hw, CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.norm_complex_rat_cast,
        CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.norm_complex_rat_cast]
    have h₂ : ((c : ℚ) : ℝ) * |((map_of_equiv_add_smul (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_arg_9361, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have hlo_133 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with h_arg_12279
    have homogeneous_pred : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [h_arg_12279, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have com_102 : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [aeval_linear_form, h_arg_12279, ← sum_eq_fiber_card_sum S io zc]
      simp only [h_loc_3846]
      exact hz.fibre a'
    have dependent_of_height_axioms : map_of_equiv_add_smul zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [directional_derivative_linear_form, h_arg_12279, ← sum_eq_fiber_card_sum S io β]
    by_contra eva_108
    rw [← dependent_of_height_axioms] at eva_108
    have h₁ := dif_105.2 lam homogeneous_pred ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / map_of_equiv_add_smul zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) h_loc_3113 h_inj_115 hΛ hlo_102
      (by rw [com_102, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ eva_108, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h_lt_849.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have commuting_matrix_polynomial_relation : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have homogeneous_pred : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [aeval_linear_form, sum_kronecker_mul, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← h_loc_6251 a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (analytic_bound_of_sum a)
    have h₁ := dif_105.2 (fun b => if b = a then (1 : ℤ) else 0) homogeneous_pred ℂ w
        (1 / B) Λ zc β _ h_loc_3113 h_inj_115 hΛ hlo_102 hle
    rw [directional_derivative_linear_form, sum_kronecker_mul, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h_loc_3846 0⟩
  have h_loc_9390 : ∀ b, IsIntegral ℤ (symplectic_comparison_of_auxiliary_bounds b) := by
    intro b
    have int_109 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (symplectic_comparison_of_auxiliary_bounds b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.eval_prod_linear_factors_1 symplectic_comparison_of_auxiliary_bounds b
    rw [hP, int_109, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have h_loc_1568 : NumberFieldIdeals_1.complex_element_condition m (τ (symplectic_comparison_of_auxiliary_bounds a₀)) := by rw [← h_loc_20984, ha₀]; exact hz.radical
  have h_le_7156 : variables_and_bounded_linear_forms B 1 ξ := ⟨dif_105.1, fun lam hl => dif_105.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := h_arg_13593 B d m F Φ τ symplectic_comparison_of_auxiliary_bounds R
      (fun i : Fin d => P.coeff i) v a₀ ξ h_loc_15222 h_le_7156 hinj h_loc_9390 h_loc_1568 h_loc_16057
    (hR F symplectic_comparison_of_auxiliary_bounds hsplit) fun i => (wed_100 i).2
  have projective_scalar_extension : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h_le_1228 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [projective_scalar_extension, ← ha₀, h_loc_20984]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.map_power_series_aeval]
  have h_loc_16488 : NumberFieldIdeals_1.compatible_coordinates π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [projective_scalar_extension, ← Finset.mul_sum, ← h_loc_10657, hlo_133 a', mul_zero]
  have h_loc_24650 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have h_cont_126 : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [projective_scalar_extension, norm_mul, Complex.norm_natCast, h_loc_10657]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (commuting_matrix_polynomial_relation _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [h_arg_9361]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr h_cont_126) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ h_le_1228 h_loc_16488 h_loc_24650
  rw [projective_scalar_extension, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (h_mem_1250 a)
  funext i
  have := congrFun h_loc_16040 i
  rw [hβ₀, CountingFieldsBounds_1.PolynomialNorms.absolute_height_bound.coordinate_factor_zero, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
