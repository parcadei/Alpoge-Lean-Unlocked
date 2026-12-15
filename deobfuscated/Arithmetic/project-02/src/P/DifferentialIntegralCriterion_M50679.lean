import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem differential_integral_criterion : differential_integral_compatibility_1 := by
  intro hO hS L Ω K _ _ _ _ _ t x ht hx B hB P h_loc_18133 hfP
  have := hx.closed
  obtain ⟨⟨o, -⟩, -⟩ := hO 1
  let e := Pi.basisFun K (Fin 1)
  let G : Finset (Fin 1 → K) := Finset.univ.biUnion fun i => (1 : Finset K).image (· • e i)
  have hch : ProjectiveKobayashiChain L Ω o G e (fun _ => is_algebraic_of_mem_adjoin_1 K (1 : Finset K)) :=
    span_union_smul_basis (L := L) (Ω := Ω) o e (fun _ => 1) (fun _ => polynomial_family_one)
  have hs1 : SamePowerClasses L Ω (is_algebraic_of_mem_adjoin_1 K (1 : Finset K)) 0 := fun V _ => by rw [vanishing_bound_lift_one, vanishing_bound_zero]
  have h1 : ∀ E, B (is_algebraic_of_mem_adjoin_1 K (1 : Finset K)) E = 0 := fun E => by
    rw [hB.symm, ParameterIdentities.right hB hs1.polynomial_expression_bound_map_of_monomials E, map_zero]
  set N := is_algebraic_of_mem_adjoin_1 K (1 : Finset K) + P with hN
  have hfN : B (exi_113 K t) N = B (exi_113 K t) P := by
    rw [hN, map_add, hB.symm (exi_113 K t), h1, zero_add]
  have hNN : B N N = B P P := by
    rw [hN, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, hB.symm P, h1]; ring
  have hmono : ∀ m : ℕ, mono (fun _ : Fin 1 => N) (Finsupp.single 0 m) = (m : ℚ) • N := fun m => by
    simp [mono]
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB (Fin 1 → K) (Fin 1) o G e _ hch ⟨0⟩ P
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / B (exi_113 K t) P + 2 * |C| / B P P + 1)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 ≤ |C| / B (exi_113 K t) P := div_nonneg (abs_nonneg _) hfP.le
    have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_loc_18133.le
    linarith
  have h_le_8298 : |C| < m * B (exi_113 K t) P := by
    have : |C| / B (exi_113 K t) P < m := by
      have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_loc_18133.le
      linarith
    rwa [div_lt_iff₀ hfP] at this
  have h_le_1496 : 2 * |C| < m * B P P := by
    have : 2 * |C| / B P P < m := by
      have : 0 ≤ |C| / B (exi_113 K t) P := div_nonneg (abs_nonneg _) hfP.le
      linarith
    rwa [div_lt_iff₀ h_loc_18133] at this
  have hei_109 : valuation_coefficient_bound o m {Finsupp.single (0 : Fin 1) m} := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨by simp, fun β hβ _ => ?_⟩
    rw [Finset.mem_singleton]
    refine Finsupp.ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simpa [Fin.sum_univ_one] using hβ
  have hmo : ∀ α ∈ ({Finsupp.single (0 : Fin 1) m} : Finset (Fin 1 →₀ ℕ)),
      mono (fun i => is_algebraic_of_mem_adjoin_1 K (1 : Finset K) + P) α = (m : ℚ) • N := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    exact hmono m
  obtain ⟨φ, hφ, hsym⟩ := hC m _ hei_109 (fun α hα => by
      rw [hmo α hα, map_smul, Rat.smul_def, hfN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C]) (by
      rw [Finset.sum_congr rfl fun α hα => by rw [hmo α hα], Finset.sum_singleton, Finset.card_singleton]
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def, hNN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C])
  have hG : (G : Set (Fin 1 → K)) = {e 0} := by
    ext w
    simp [G]
  have h_loc_4613 : (polynomial_expression_bound_map_of_monomials e '' (G : Set (Fin 1 → K))) ^ m = {X 0 ^ m} := by
    rw [hG, Set.image_singleton, Set.singleton_pow]
    simp [polynomial_expression_bound_map_of_monomials, e]
  have commuting_matrix_polynomial_relation := mem_span_of_valuation_tests (hsym ⊤ over_top)
  rw [h_loc_4613, Submodule.mem_span_singleton] at commuting_matrix_polynomial_relation
  obtain ⟨a, ha⟩ := commuting_matrix_polynomial_relation
  have ha0 : a ≠ 0 := by rintro rfl; exact hφ (by rw [← ha, zero_smul])
  have co_mul_vec_eq_map_of_real_mul_vec : φ.coeff (Finsupp.single 0 m) = a := by
    rw [← ha, coeff_smul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  have hE : EffectiveForm_1 L Ω ((m : ℚ) • P) := by
    refine vanishing_iff_exists_bounded_section.mpr ⟨a, ha0, fun V hV => ?_⟩
    have h2 := variable_pow_eq_sum_iff_map (lcoeff K (Finsupp.single (0 : Fin 1) m)) (hsym V hV)
    rw [h_loc_4613, Set.image_singleton] at h2
    have h3 : lcoeff K (Finsupp.single (0 : Fin 1) m) (X 0 ^ m) = 1 := by
      rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    rw [h3] at h2
    have h4 := valuation_le_of_relation (S := {1}) (γ' := 1) (fun s hs => by rw [Set.mem_singleton_iff.mp hs, map_one]) h2
    rwa [lcoeff_apply, co_mul_vec_eq_map_of_real_mul_vec, mul_one] at h4
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.ne'
  have := effective_form_smul (q := 1 / (m : ℚ)) (by positivity) hE
  rwa [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul] at this

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
