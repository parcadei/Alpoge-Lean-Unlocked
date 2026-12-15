import Mathlib
import P.NoetherianSetSystem_M14070
import P.DerivEqSubBaseValue_M40863
import P.ArithmeticScaleBounds_M27417
import P.FiniteTypeOfOpenFiberPoint_M90807

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C

open Polynomial UpperHalfPlane

noncomputable section

namespace AnalyticWeierstrass_1

theorem countable_special_linear_group_int : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem countable_matrix_point_fiber (h_arg_2010 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) (N : ℕ) (x : ℂ) :
    {y | complex_polynomial_relation N x y}.Countable := by
  have := countable_special_linear_group_int
  by_cases h : ∃ h_lt_532 : ℍ, modular_function h_lt_532 = x
  · obtain ⟨h_lt_532, h_le_4907⟩ := h
    have hsub : {y | complex_polynomial_relation N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => complex_differential_factor ((N : ℂ) * ((γ • h_lt_532 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := h_arg_2010 h_lt_532 τ (h_le_4907.trans hx)
      refine ⟨γ, ?_⟩
      show complex_differential_factor ((N : ℂ) * ((γ • h_lt_532 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', complex_restrict_upper_half_plane, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | complex_polynomial_relation N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem exists_finite_field_parameters (h_arg_2010 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) (h_arg_9230 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | complex_polynomial_relation N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := h_arg_9230 N hN
  have h_loc_4613 : {y | complex_polynomial_relation N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have eva_108 : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | complex_polynomial_relation N x y} := by
      rw [h_loc_4613]
      ext y
      simp [h0]
    rw [this]
    exact countable_matrix_point_fiber h_arg_2010 N x
  rw [h_loc_4613]
  exact Polynomial.finite_setOfPred_isRoot eva_108

end AnalyticWeierstrass_1

theorem algebraic_relation_of_integral_finset
    (h_loc_8091 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → complex_polynomial_relation N (σ x) (σ y))
    (integral_finset : exists_dvd_of_box_dimension) : intermediate_polynomial_condition_46 := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (not_complex_relation_zero _ _)
  have hfin := AnalyticWeierstrass_1.exists_finite_field_parameters EllipticFunctionArithmetic.J.elliptic_differential_property EllipticFunctionArithmetic.J.elliptic_polynomial_identity_1 N hN x
  have hlo_123 : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra trace_bound_of_entry_bounds
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := integral_finset (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y trace_bound_of_entry_bounds m
    have h_loc_12867 : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : complex_polynomial_relation N (σ x) (σ y) := h_loc_8091 (σ : ℂ →+* ℂ) N x y hxy
    rw [h_loc_12867, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact hlo_123.restrictScalars ℚ

end

end EllipticFunctionArithmetic.C


namespace EllipticFunctionArithmetic.C

open Polynomial

noncomputable section

theorem intermediate_field_criterion_10 : intermediate_field_boundedness := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let auxiliary_coefficient_bound := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => auxiliary_coefficient_bound.repr ⟨_, hmem i l⟩ j
  have eq_zero_of_rat_mul_integral : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (eq_zero_of_rat_mul_integral i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (eq_zero_of_rat_mul_integral i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (auxiliary_coefficient_bound j : ℂ), Ψ, ?_, ?_⟩
  · exact auxiliary_coefficient_bound.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (auxiliary_coefficient_bound j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, auxiliary_coefficient_bound.repr ⟨_, hmem i l⟩ j • auxiliary_coefficient_bound j : W) : ℂ) := by rw [auxiliary_coefficient_bound.sum_repr]
        _ = ∑ j, f i l j • (auxiliary_coefficient_bound j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, complexify_bivariate_polynomial, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end EllipticFunctionArithmetic.C


namespace EllipticFunctionArithmetic.C

open Polynomial UpperHalfPlane

noncomputable section

namespace AnalyticWeierstrass_1

theorem continuous_eval_eval_1 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem exists_nearby_algebraic (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem is_open_matrix_domain : IsOpen matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im

theorem matrix_compatibility_locus_convex : Convex ℝ matrix_point_compatibility := by
  intro u hu v wed_100 a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := wed_100
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem is_open_image_of_complex_map : ∀ s ⊆ matrix_point_compatibility, IsOpen s → IsOpen (complex_differential_factor '' s) := by
  have han : AnalyticOnNhd ℂ complex_differential_factor matrix_point_compatibility := (EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.1.1).analyticOnNhd is_open_matrix_domain
  rcases han.is_constant_or_isOpen matrix_compatibility_locus_convex.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [complex_restrict_upper_half_plane, hτ] at this
    simp at this
  · exact h

end AnalyticWeierstrass_1

theorem linear_independence_of_algebraic_condition (hG : intermediate_polynomial_condition_46) : field_polynomial_extension_condition := by
  intro N hN Φ hΦ q b Ψ hb h_mem_1416
  subst h_mem_1416
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (complex_differential_factor u) (complex_differential_factor ((N : ℂ) * u)) (complexify_bivariate_polynomial Alg_100 (Ψ j))
    have hjc : ContinuousOn complex_differential_factor matrix_point_compatibility := (EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) matrix_point_compatibility matrix_point_compatibility := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g matrix_point_compatibility :=
      (AnalyticWeierstrass_1.continuous_eval_eval_1 (complexify_bivariate_polynomial Alg_100 (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have house_zero_2 : ∀ u ∈ matrix_point_compatibility, g u = 0 := by
      by_contra eva_108
      push Not at eva_108
      obtain ⟨u0, hu0, hg0⟩ := eva_108
      set s : Set ℂ := matrix_point_compatibility ∩ g ⁻¹' {0}ᶜ with h_arg_4937
      have hs : IsOpen s := hcont.isOpen_inter_preimage AnalyticWeierstrass_1.is_open_matrix_domain isOpen_compl_singleton
      have hopen := AnalyticWeierstrass_1.is_open_image_of_complex_map s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (complex_differential_factor u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, h_arg_14791, h_loc_18223⟩ := AnalyticWeierstrass_1.exists_nearby_algebraic (complex_differential_factor u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball h_loc_18223
      have h_lt_1125 : 0 < u1.im := hu1
      have h_lt_503 : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : complex_polynomial_relation N (complex_differential_factor u1) (complex_differential_factor ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 h_lt_1125, UpperHalfPlane.mk _ h_lt_503, ?_, ?_, ?_⟩
        · simp only
        · rw [← complex_restrict_upper_half_plane, UpperHalfPlane.coe_mk]
        · rw [← complex_restrict_upper_half_plane, UpperHalfPlane.coe_mk]
      have hx1 : complex_differential_factor u1 ∈ algebraicClosure ℚ ℂ := hw ▸ h_arg_14791
      have hy1 : complex_differential_factor ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := algebraic_of_modular_relation hG N _ _ hrel hx1
      have h_le_1160 := (hΦ _ _).2 hrel
      have szp_100 := (eval_complexify_bivariate_sum Alg_100 b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 h_le_1160 j
      apply hg1
      show evalEval (complex_differential_factor u1) (complex_differential_factor ((N : ℂ) * u1)) (complexify_bivariate_polynomial Alg_100 (Ψ j)) = 0
      have he := eval_complexify_bivariate Alg_100 ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [szp_100, map_zero] at he
      exact he
    have h0 := house_zero_2 (τ : ℂ) τ.im_pos
    have h_loc_20515 : complex_differential_factor ((N : ℂ) * (τ : ℂ)) = modular_function τ' := by rw [← hτ', complex_restrict_upper_half_plane]
    show evalEval (modular_function τ) (modular_function τ') (complexify_bivariate_polynomial Alg_100 (Ψ j)) = 0
    rw [← h_loc_20515, ← complex_restrict_upper_half_plane]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem curve_vanishing_of_box_dimension
    (h_loc_8091 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → complex_polynomial_relation N (σ x) (σ y))
    (integral_finset : exists_dvd_of_box_dimension) : vanishing_of_many_curve_points_2 :=
  curve_vanishing_of_field_bound EllipticFunctionArithmetic.J.elliptic_polynomial_identity_1 intermediate_field_criterion_10 (linear_independence_of_algebraic_condition (algebraic_relation_of_integral_finset h_loc_8091 integral_finset))

end

end EllipticFunctionArithmetic.C

