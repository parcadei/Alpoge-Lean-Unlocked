import P.SublatticeShiftAndTailConditions_M88220
import P.Jump_M41329

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open w_arith.V.EffectiveForm_1

namespace absolute_height_bound

theorem aeval_comp_alg_hom {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem map_directional_derivative {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : map_of_equiv_add_smul (φ ∘ e) (φ ∘ v) f = φ (map_of_equiv_add_smul e v f) := by
  simp only [map_of_equiv_add_smul, map_sum, map_mul, aeval_comp_alg_hom, Function.comp_apply]

theorem directional_map_variable {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    map_of_equiv_add_smul e v (MvPolynomial.X j) = v j := by
  unfold map_of_equiv_add_smul
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem directional_eval_sum_smul {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : map_of_equiv_add_smul e v (∑ i ∈ s, f i) = ∑ i ∈ s, map_of_equiv_add_smul e v (f i) := by
  simp only [map_of_equiv_add_smul, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem polynomial_condition_of_dvd {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : weighted_integer_polynomial_condition M e v f) (hM : M' ∣ M) : weighted_integer_polynomial_condition M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem lift_factorial_bounds {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.apply_le_iterate_succ (i := 1) (show g + 2 ≤ G^[1] g from h.add_two_le_majorant_1 g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.mat_101 (h.factorial_mul_exp_pow_le h₁) (h.pow_le_span_bounded_monomials h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.weight_lt_of_boundary_bound (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem exists_root_of_linear_product {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem eval_prod_linear_factors_1 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem map_power_series_aeval {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem norm_complex_rat_cast (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem coordinate_factor_zero {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : PolynomialNorms.coordinate_factor z 0 = 0 := by
  funext i
  simp [PolynomialNorms.coordinate_factor]

end absolute_height_bound

open absolute_height_bound in
theorem absolute_height_bound_2 : PolynomialNorms.absolute_height_bound := by
  intro exists_bihomogeneous_coordinates inertia_action_of_finite_order archimedean_polynomial_bound integral_polynomial_norm_bound G G' hG h_arg_3967 h_arg_13593 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v wed_100
  set B := G (g + 2) with hB
  obtain ⟨h_loc_22652, h_lt_39⟩ := lift_factorial_bounds hG g
  have h_lt_849 : 0 < B := lt_of_lt_of_le (by omega) (hG.1.add_two_le_majorant_1 (g + 2))
  have h_loc_2237 : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.add_two_le_majorant_1 (g + 2); omega) h_loc_22652
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have h_loc_11640 : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, symplectic_comparison_of_auxiliary_bounds, hinj, hsplit⟩ := integral_polynomial_norm_bound (z 0) d h_loc_11640 rfl
  obtain ⟨zc, bounded_integral_weighted_coeff⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (symplectic_comparison_of_auxiliary_bounds a) := ⟨_, rfl⟩
  have h_loc_20984 : ∀ a, zc a = τ (symplectic_comparison_of_auxiliary_bounds a) := fun a => by rw [bounded_integral_weighted_coeff]
  have h_le_4260 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have h_mem_2499 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← h_mem_2499, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, h_loc_20984]
  have h_mem_1250 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_le_4260]
    exact eval_prod_linear_factors_1 zc a
  have h_ne_zero_473 : ∀ b, ∃ a, zc a = z b := fun b => by
    apply exists_root_of_linear_product
    rw [← h_le_4260, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io h_loc_3846 using h_ne_zero_473
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (h_mem_1250 a)
  choose analytic_bound_of_sum h_loc_6251 using hcz
  have h_inj_115 : Function.Injective zc := by rw [bounded_integral_weighted_coeff]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective analytic_bound_of_sum := fun a a' h => h_inj_115 (by rw [← h_loc_6251, ← h_loc_6251, h])
    simpa using Fintype.card_le_of_injective analytic_bound_of_sum this
  have con_105 : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible h_loc_11640).separable
  obtain ⟨R, hR⟩ := archimedean_polynomial_bound d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have h_loc_16040 : PolynomialNorms.coordinate_factor zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc h_le_4260
  have h_loc_1539 : PolynomialNorms.exists_sum_mul_of_mem_gen zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [PolynomialNorms.exists_sum_mul_of_mem_gen]
    rw [← h_le_4260, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_loc_16057 : PolynomialNorms.exists_sum_mul_of_mem_gen symplectic_comparison_of_auxiliary_bounds = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [PolynomialNorms.exists_sum_mul_of_mem_gen]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have h_loc_10657 : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, h_loc_3846]
  set w := NormedField.toAbsoluteValue ℂ with h_arg_5646
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have h_loc_3113 : PolynomialNorms.SublatticeShiftAndTailConditions w B (1 / B) := (inertia_action_of_finite_order B h_lt_849).1
  set Λ : ℝ := 1 / G' g with h_arg_9361
  have hΛ : 0 ≤ Λ := by positivity
  have h_lt_352 : Λ < 1 := by rw [h_arg_9361, div_lt_one (by linarith)]; exact h_loc_2237
  have hlo_102 : ∀ f, Bounded_1 B f →
      w (map_of_equiv_add_smul (PolynomialNorms.exists_sum_mul_of_mem_gen zc) (PolynomialNorms.coordinate_factor zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (PolynomialNorms.exists_sum_mul_of_mem_gen zc) f) := by
    intro f hf
    have hf' : Bounded_1 (G' g) f := (exists_bihomogeneous_coordinates (Fin d) (Fin d) B (G' g) f 0).1 h_loc_22652 hf
    obtain ⟨h₁, -⟩ := wed_100 f hf'
    have e₁ : map_of_equiv_add_smul (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((map_of_equiv_add_smul (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := map_directional_derivative (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            aeval_comp_alg_hom (Rat.castHom ℂ) _ f
    rw [h_loc_1539, h_loc_16040, e₁, e₂, hw, hw, norm_complex_rat_cast, norm_complex_rat_cast]
    have h₂ : ((G' g : ℚ) : ℝ) * |((map_of_equiv_add_smul (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [h_arg_9361, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have hlo_133 : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((exists_bihomogeneous_coordinates (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (exists_bihomogeneous_coordinates (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : Bounded_1 (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (exists_bihomogeneous_coordinates (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have com_102 : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, h_loc_3846]
      exact hz.fibre a'
    have dependent_of_height_axioms : map_of_equiv_add_smul zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [directional_eval_sum_smul, directional_map_variable]
    by_contra eva_108
    rw [← dependent_of_height_axioms] at eva_108
    have h₁ := h_arg_3967 (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / map_of_equiv_add_smul zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) con_105 hx
          h_loc_3113 h_inj_115 hΛ hlo_102
      (by rw [com_102, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ eva_108, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast h_lt_849.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have commuting_matrix_polynomial_relation : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : Bounded_1 (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (exists_bihomogeneous_coordinates (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((exists_bihomogeneous_coordinates (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← h_loc_6251 a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (analytic_bound_of_sum a)
    have h₁ := h_arg_3967 (g + 2) d ℂ w (1 / B) Λ zc β _ _ con_105 hX h_loc_3113 h_inj_115 hΛ hlo_102 hle
    rw [directional_map_variable, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, h_loc_3846 0⟩
  have h_loc_9390 : ∀ b, IsIntegral ℤ (symplectic_comparison_of_auxiliary_bounds b) := by
    intro b
    have int_109 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (symplectic_comparison_of_auxiliary_bounds b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact eval_prod_linear_factors_1 symplectic_comparison_of_auxiliary_bounds b
    rw [hP, int_109, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have h_loc_1568 : NumberFieldIdeals_1.complex_element_condition m (τ (symplectic_comparison_of_auxiliary_bounds a₀)) := by rw [← h_loc_20984, ha₀]; exact hz.radical
  have h_loc_4218 : ∀ f, Bounded_1 B f → weighted_integer_polynomial_condition (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    polynomial_condition_of_dvd (wed_100 f ((exists_bihomogeneous_coordinates (Fin d) (Fin d) _ _ f 0).1 h_loc_22652 hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial h_loc_22652))
  have hI := h_arg_13593 (g + 2) d m F τ symplectic_comparison_of_auxiliary_bounds R
      (fun i : Fin d => P.coeff i) v a₀ con_105 hinj h_loc_9390 h_loc_1568 h_loc_16057
    (hR F symplectic_comparison_of_auxiliary_bounds hsplit) h_loc_4218
  have projective_scalar_extension : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have h_le_1228 : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [projective_scalar_extension, ← ha₀, h_loc_20984]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, map_power_series_aeval]
  have h_loc_16488 : NumberFieldIdeals_1.compatible_coordinates π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [projective_scalar_extension, ← Finset.mul_sum, ← h_loc_10657, hlo_133 a', mul_zero]
  have h_loc_24650 : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have h_cont_126 : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast h_lt_39
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [projective_scalar_extension, norm_mul, Complex.norm_natCast, h_loc_10657]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (commuting_matrix_polynomial_relation _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [h_arg_9361]; ring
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
  rw [hβ₀, coordinate_factor_zero, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
