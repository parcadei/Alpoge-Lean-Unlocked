import Mathlib
import P.WeightedIrreducibilityBounds_M22481

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.analytic_descent_1.Pol_101
open Polynomial

theorem monic_root_norm_bound {R : ℕ} {P : ℤ[X]} (P0 : P ≠ 0) (projections_preserve_neg_eigenspace : ∀ i, |P.coeff i| ≤ R) {z : ℂ}
    (hz : aeval z P = 0) : ‖z‖ ≤ R + 1 := by
  have entry_condition : P.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 P0
  have hr : (P.map (algebraMap ℤ ℂ)).IsRoot z := by rw [IsRoot, eval_map, ← aeval_def]; exact hz
  have h := hr.norm_lt_cauchyBound entry_condition
  have hs : (Finset.range (P.map (algebraMap ℤ ℂ)).natDegree).sup (fun k => ‖(P.map (algebraMap ℤ ℂ)).coeff k‖₊) ≤ (R : NNReal) :=
    Finset.sup_le fun k _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coeff_map, algebraMap_int_eq, eq_intCast, NNReal.coe_natCast, Complex.norm_intCast]
      exact_mod_cast projections_preserve_neg_eigenspace k
  have hl : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, leadingCoeff_map_of_injective (RingHom.injective_int _), algebraMap_int_eq,
      eq_intCast, NNReal.coe_one, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 P0)
  have hc : cauchyBound (P.map (algebraMap ℤ ℂ)) ≤ R + 1 := by
    unfold cauchyBound
    exact add_le_add ((div_le_self (by positivity) hl).trans hs) le_rfl
  have := NNReal.coe_le_coe.2 (h.trans_le hc).le
  rw [coe_nnnorm] at this
  simpa using this

theorem cast_eval_eq_aeval (O : ValuationSubring ℂ) (p : ℤ[X]) (x : O) :
    (((p.map (Int.castRingHom O)).eval x : O) : ℂ) = aeval (x : ℂ) p := by
  rw [eval_map, aeval_def, algebraMap_int_eq]
  have := Polynomial.hom_eval₂ p (Int.castRingHom O) O.subtype x
  rw [RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom ℂ)] at this
  exact this

theorem local_height_condition_holds_4 : bounded_degree_extension_containing_integral := by
  intro ζ R hR hi dependent_of_height_axioms
  obtain ⟨P, P0, BoundedMatrixComparison, projections_preserve_neg_eigenspace, compatible_residue_maps⟩ := dependent_of_height_axioms
  have hR1 : 1 ≤ R := le_trans (by norm_num) (show 65536 ≤ R from hR)
  have exists_congruent_lift_of_small_coordinates : (minpoly ℤ ζ).Monic := minpoly.monic hi
  have h_loc_4928 : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hi compatible_residue_maps
  have g_of_lefschetz_and_symmetric_operators : (minpoly ℤ ζ).natDegree ≤ R := (Polynomial.natDegree_le_of_dvd h_loc_4928 P0).trans BoundedMatrixComparison
  have normalized_eval_pow_pos : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hi
  have h_loc_22104 : ∀ z : ℂ, aeval z (minpoly ℤ ζ) = 0 → ‖z‖ ≤ R + 1 := fun z hz =>
    monic_root_norm_bound P0 projections_preserve_neg_eigenspace (by obtain ⟨q, hq⟩ := h_loc_4928; rw [hq, map_mul, hz, zero_mul])
  have gc : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R : ℕ) : ℤ) := by
    intro i
    have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := R + 1) i exists_congruent_lift_of_small_coordinates (IsAlgClosed.splits _) (fun z hz => h_loc_22104 z (by
      rw [mem_roots (map_monic_ne_zero exists_congruent_lift_of_small_coordinates), IsRoot, eval_map, ← aeval_def] at hz; exact hz))
    rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
    have h2 : ((R : ℝ) + 1) ^ ((minpoly ℤ ζ).natDegree - i) * ((minpoly ℤ ζ).natDegree.choose i : ℝ) ≤
        (((R + 1) ^ R * 2 ^ R : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos g_of_lefschetz_and_symmetric_operators)) (by positivity) (by positivity)
    have h3 := h.trans h2
    exact_mod_cast h3
  have hB1 : 1 ≤ (R + 1) ^ R * 2 ^ R * R := Nat.mul_pos (by positivity) hR1
  have inverse_data_height_bound : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := fun i => (gc i).trans (by
    exact_mod_cast Nat.le_mul_of_pos_right _ hR1)
  have upper_lift_mem_of_bound : ∀ i, |(derivative (minpoly ℤ ζ)).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := by
    intro i
    rw [coeff_derivative]
    by_cases h : i + 1 ≤ (minpoly ℤ ζ).natDegree
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)]
      have := gc (i + 1)
      push_cast at this ⊢
      exact mul_le_mul this (by exact_mod_cast h.trans g_of_lefschetz_and_symmetric_operators) (by positivity) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]; positivity
  have representation_bound : |(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| ≤
      (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree)
      (x := (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ)) (fun i j => by
        rw [AbsoluteValue.abs_apply]
        unfold sylvester
        rw [Matrix.of_apply]
        induction j using Fin.addCases with
        | left j => rw [Fin.addCases_left]; split_ifs; exacts [upper_lift_mem_of_bound _, by rw [abs_zero]; positivity]
        | right j => rw [Fin.addCases_right]; split_ifs; exacts [inverse_data_height_bound _, by rw [abs_zero]; positivity])
    rw [Fintype.card_fin, AbsoluteValue.abs_apply] at h
    have hc : (minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree ≤ 2 * R := by
      have := natDegree_derivative_le (minpoly ℤ ζ); omega
    refine h.trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by exact_mod_cast hB1) hc)
      (by positivity) (by positivity)
  have padic_field_derivation : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) ≠ 0 := by
    intro h0
    have hQ := congrArg (Int.castRingHom ℚ) h0
    rw [← resultant_map_map, map_zero] at hQ
    have e1 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (minpoly ℤ ζ)
    have e2 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (derivative (minpoly ℤ ζ))
    have hs : ((minpoly ℤ ζ).map (Int.castRingHom ℚ)).Separable := by
      rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
      exact (minpoly.irreducible (hi.tower_top (A := ℚ))).separable
    rw [← e1, ← e2] at hQ
    rw [← derivative_map] at hQ
    exact resultant_ne_zero (R := ℚ) _ _ hs hQ

  have cpos : 0 < ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs := Int.natAbs_pos.2 padic_field_derivation
  refine ⟨((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1), ?_, Nat.mul_pos cpos (Nat.succ_pos R), ?_, ?_, ?_⟩
  ·
    have h_exists_127 : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs ≤
        (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) := by
      have : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℤ) ≤
          (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact representation_bound
      exact_mod_cast this
    have analytic_at_of_local_condition : PolynomialMatrix_4.Le 0 R R := PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl
    have l1 : PolynomialMatrix_4.Le 1 R (R + 1) := analytic_at_of_local_condition.add (PolynomialMatrix_4.Le.exists_exponential_counting_parameters (by norm_num))
    have h_loc_18896 : PolynomialMatrix_4.Le 3 R ((R + 1) ^ R) := l1.pow (analytic_at_of_local_condition.mono (by norm_num))
    have h_loc_9915 : PolynomialMatrix_4.Le 3 R (2 ^ R) := (PolynomialMatrix_4.Le.exists_exponential_counting_parameters (j := 1) (by norm_num)).pow (analytic_at_of_local_condition.mono (by norm_num))
    have count_le_succ_height_mul_pi : PolynomialMatrix_4.Le 5 R ((R + 1) ^ R * 2 ^ R * R) := (h_loc_18896.mul h_loc_9915).mul (analytic_at_of_local_condition.mono (by norm_num))
    have h_loc_21460 : PolynomialMatrix_4.Le 1 R (2 * R) := (PolynomialMatrix_4.Le.exists_exponential_counting_parameters (j := 0) (by norm_num)).mul analytic_at_of_local_condition
    have base_le_threshold : PolynomialMatrix_4.Le 7 R (((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := count_le_succ_height_mul_pi.pow (h_loc_21460.mono (by norm_num))
    have h_loc_10482 : PolynomialMatrix_4.Le 8 R ((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := (h_loc_21460.norm_group_error_le.mono (by norm_num)).mul base_le_threshold
    have polynomial_continuity_2 := h_loc_10482.mul (l1.mono (by norm_num))
    calc _ ≤ (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) * (R + 1) := Nat.mul_le_mul_right _ h_exists_127
      _ ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 9 R := polynomial_continuity_2 (by exact hR)
      _ ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images R R := PolynomialMatrix_4.refinement_mono_left (le_trans (by norm_num) (show 65536 ≤ R from hR)) R
      _ = PolynomialMatrix_4.E 1 R := rfl
      _ ≤ PolynomialMatrix_4.E 5 R := PolynomialMatrix_4.exp_bound_mono (by norm_num) R
  ·
    refine ⟨hi, fun σ => ?_⟩
    have hz : aeval (σ ζ) P = 0 := by
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ P
      rw [compatible_residue_maps, map_zero] at this; exact this
    calc ‖σ ζ‖ ≤ R + 1 := monic_root_norm_bound P0 projections_preserve_neg_eigenspace hz
      _ ≤ ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (R + 1) cpos
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  ·
    intro O σ wed_100 hI
    by_contra eva_108
    have h_mem_2122 : ζ ∈ O := SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart O hi
    have hb : IsIntegral ℤ (σ ζ) := hi.map (σ : ℂ →+* ℂ).toIntAlgHom
    have hbO : σ ζ ∈ O := SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart O hb
    have hlt := hI ζ (hi.tower_top (A := ℚ)).isAlgebraic h_mem_2122
    have h_loc_21168 : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨ζ, h_mem_2122⟩ = 0 :=
      Subtype.ext (by rw [cast_eval_eq_aeval]; exact minpoly.aeval ℤ ζ)
    have gb : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨σ ζ, hbO⟩ = 0 := Subtype.ext (by
      rw [cast_eval_eq_aeval]
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ (minpoly ℤ ζ)
      rw [minpoly.aeval, map_zero] at this; exact this)
    have hfac := mul_divByMonic_eq_iff_isRoot.2 h_loc_21168
    have h_loc_13085 : (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_mem_2122⟩)).eval ⟨σ ζ, hbO⟩ = 0 := by
      have := congrArg (eval ⟨σ ζ, hbO⟩) hfac
      rw [eval_mul, eval_sub, eval_X, eval_C, gb] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => eva_108 (congrArg Subtype.val e))
    have has_deriv_at_radial_eval : (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, h_mem_2122⟩ =
        (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_mem_2122⟩)).eval ⟨ζ, h_mem_2122⟩ := by
      conv_lhs => rw [← hfac]
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, sub_self, zero_mul, add_zero]
    obtain ⟨w, hw⟩ : (⟨ζ, h_mem_2122⟩ - ⟨σ ζ, hbO⟩ : O) ∣ (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, h_mem_2122⟩ := by
      rw [has_deriv_at_radial_eval]
      have := sub_dvd_eval_sub (⟨ζ, h_mem_2122⟩ : O) ⟨σ ζ, hbO⟩ (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, h_mem_2122⟩))
      rwa [h_loc_13085, sub_zero] at this
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (f := minpoly ℤ ζ) (g := derivative (minpoly ℤ ζ))
      (m := (minpoly ℤ ζ).natDegree) (n := (derivative (minpoly ℤ ζ)).natDegree) (hf := le_rfl) (hg := le_rfl) (H := Or.inl normalized_eval_pow_pos.ne')
    have hO := congrArg (fun F => (F.map (Int.castRingHom O)).eval (⟨ζ, h_mem_2122⟩ : O)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C, eval_C] at hO
    rw [h_loc_21168, zero_mul, zero_add, ← derivative_map, hw] at hO
    have hD : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) =
        (ζ - σ ζ) * ((w * (q.map (Int.castRingHom O)).eval ⟨ζ, h_mem_2122⟩ : O) : ℂ) := by
      have h1 := congrArg Subtype.val hO
      have e2 : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : O) : ℂ) =
          (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by simp
      rw [eq_intCast, e2] at h1
      rw [← h1]
      exact congrArg Subtype.val (mul_assoc _ _ _)
    have residue_vector_pair : O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) < 1 := by
      rw [hD, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one _)) ?_
      rw [Valuation.map_sub_swap]; exact hlt
    have vA : O.valuation ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
        O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by
      have e : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
          ((|(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| : ℤ) : ℂ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      rw [e]
      rcases abs_choice ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))) with h | h
      · rw [h]
      · rw [h, Int.cast_neg, Valuation.map_neg]
    have valuation_nat_eq_one_of_comap_eq : O.valuation (((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ)) : ℂ) < 1 := by
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O _))) (vA ▸ residue_vector_pair)
    exact absurd wed_100 (ne_of_lt valuation_nat_eq_one_of_comap_eq)
  ·
    intro k _
    obtain ⟨k', hk', a, b, c⟩ := finite_scale_index.H.U.exists_equivariant_coordinate_extension k (κ := Empty) (ι := Unit) (p := (minpoly ℤ ζ).map MvPolynomial.C)
      (exists_congruent_lift_of_small_coordinates.map _) (u := (Empty.elim : Empty → ℂ)) (fun i => i.elim) (a := fun _ => ζ) (fun _ => by
        rw [Polynomial.eval₂_map, RingHom.ext_int ((SiegelGeometry.scalar_extension_condition_1.eval_int_mv_polynomial (Empty.elim : Empty → ℂ)).comp MvPolynomial.C) (algebraMap ℤ ℂ),
          ← aeval_def]
        exact minpoly.aeval ℤ ζ)
    rw [Fintype.card_unit, pow_one, natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)] at c
    refine ⟨k', hk', a, b (), c.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact g_of_lefschetz_and_symmetric_operators.trans ((Nat.le_succ R).trans (Nat.le_mul_of_pos_left (R + 1) cpos))

end PolynomialMethods.analytic_descent_1.Pol_101
