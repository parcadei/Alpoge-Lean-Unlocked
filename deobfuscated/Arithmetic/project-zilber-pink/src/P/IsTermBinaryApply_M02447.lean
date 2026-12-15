import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ExistsAnalyticCoordinateFamily_M55798
import P.ExistsUpperTriangularFactor_M73298
import P.ChartDerivativeEq_M29894
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.B

open Filter Topology MvPolynomial
open AnalyticFieldExtensions_1.Z (analytic_on_complex_ball analytic_parameter_space)

noncomputable section

def is_term_binary_apply (f : analytic_on_complex_ball) (s : analytic_parameter_space) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : analytic_parameter_space → ℂ) s / 12

def eval_optional_coordinate {n : ℕ} (z : Fin n → analytic_on_complex_ball) (o : Option (Fin n)) (s : analytic_parameter_space) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => is_term_binary_apply (z b) s

theorem det_den_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem exists_mobius_relation {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : EllipticFunctionArithmetic.complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor a) (AnalyticFieldExtensions_1.complex_differential_factor b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, EllipticFunctionArithmetic.mobius_relation M b a := by
  have hN := EllipticFunctionArithmetic.J.ModularLinearIndependence.pos_of_complex_polynomial_relation h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := EllipticFunctionArithmetic.J.elliptic_differential_property τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := EllipticFunctionArithmetic.J.elliptic_differential_property τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : EllipticFunctionArithmetic.mobius_relation ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_inverse_relation β τ'
    rwa [← hβ] at this
  have dot_product_singleton_words : EllipticFunctionArithmetic.mobius_relation (AnalyticFieldExtensions_1.Z.PolynomialDifferential_4.transform_lie_functional (EllipticFunctionArithmetic.J.coefficient_bound_of_algebraic_independence N)) τ' τ :=
    AnalyticFieldExtensions_1.Z.PolynomialDifferential_4.mobius_relation_inverse (by rw [hτ']; exact EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_dilation N hN τ)
  have ad_cube_apply_eq_ad_apply : EllipticFunctionArithmetic.mobius_relation (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_modular_action α τ
    rwa [← hα] at this
  exact ⟨_, EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp (EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp m1 dot_product_singleton_words) ad_cube_apply_eq_ad_apply⟩

theorem exists_matrix_of_differential_relation {N : ℕ} (z w : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) (hw : ∀ s, 0 < ((w : analytic_parameter_space → ℂ) s).im)
    (h : ∀ s, EllipticFunctionArithmetic.complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor ((z : analytic_parameter_space → ℂ) s)) (AnalyticFieldExtensions_1.complex_differential_factor ((w : analytic_parameter_space → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, EllipticFunctionArithmetic.mobius_relation M ((w : analytic_parameter_space → ℂ) s) ((z : analytic_parameter_space → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := AnalyticFieldExtensions_1.Z.PolynomialDifferential_4.exists_small_relation_of_card_bound AnalyticFieldExtensions_1.Z.PolynomialDifferential_4.analytic_parameter_space_uncountable
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | EllipticFunctionArithmetic.mobius_relation M ((w : analytic_parameter_space → ℂ) s) ((z : analytic_parameter_space → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := exists_mobius_relation (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, AnalyticFieldExtensions_1.Z.PolynomialDifferential_4.analytic_relation_of_uncountable_set AnalyticFieldExtensions_1.Z.AnalyticPolynomial_4.analytic_subfield_condition_holds w.2 z.2 M _ hM fun s hs => hs⟩

theorem vanishing_iff_complex_relation (hΦ : even_theta_relations_compatibility) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ EllipticFunctionArithmetic.complex_polynomial_relation N (y i) (y a) := by
  obtain ⟨Φ, -, h_analytic_55⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, h_analytic_55]

theorem exists_theta_coordinate_family (hΦ : even_theta_relations_compatibility) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : AlgebraicCoordinateData k x J T1 I) :
    ∃ z : Fin n → analytic_on_complex_ball, (∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) ∧
      (∀ i, (fun s => AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) ∈ analytic_on_complex_ball) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : analytic_parameter_space → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 curve_point_vanishing_of_fiber_hypotheses : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * eval_optional_coordinate z o s + curve_point_vanishing_of_fiber_hypotheses ≠ 0 ∧ is_term_binary_apply (z i) s * (c2 * eval_optional_coordinate z o s + curve_point_vanishing_of_fiber_hypotheses) = c0 * eval_optional_coordinate z o s + c1 := by
  obtain ⟨z, has_fderiv_at_im_of_has_deriv_at, hj, hrel, h_loc_18154, hcst⟩ := exists_analytic_coordinate_family k x J T1 I hP
  refine ⟨z, has_fderiv_at_im_of_has_deriv_at, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, h_loc_10277, N, hN⟩ := hP.exists_scalar_transform_of_homogeneous i hi
  obtain ⟨G, hG⟩ := vanishing_iff_complex_relation hΦ k i a N (EllipticFunctionArithmetic.J.ModularLinearIndependence.pos_of_complex_polynomial_relation hN)
  obtain ⟨M, hM⟩ := exists_matrix_of_differential_relation (z i) (z a) (has_fderiv_at_im_of_has_deriv_at i) (has_fderiv_at_im_of_has_deriv_at a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : analytic_parameter_space → ℂ) s + M 1 1 ≠ 0 := fun s => det_den_ne_zero (hM s).1 (has_fderiv_at_im_of_has_deriv_at a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := h_loc_18154 a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * eval_optional_coordinate z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : analytic_parameter_space → ℂ) s + M 1 1 := by
      rw [huv]; simp only [eval_optional_coordinate, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [eval_optional_coordinate, Option.elim_none, is_term_binary_apply]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨h_loc_10277, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * eval_optional_coordinate z (some a) s + M 1 1 =
        M 1 0 * (z a : analytic_parameter_space → ℂ) s + M 1 1 := by
      simp only [eval_optional_coordinate, Option.elim_some, is_term_binary_apply]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : analytic_parameter_space → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : analytic_parameter_space → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [eval_optional_coordinate, Option.elim_some, is_term_binary_apply]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end AnalyticFieldExtensions_2.B
