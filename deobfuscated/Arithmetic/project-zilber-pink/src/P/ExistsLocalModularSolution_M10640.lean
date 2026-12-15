import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.FgAdjoinAndIsTranscendenceBasis_M23203
import P.ValueDirectSumGeLogCard_M30706
import P.EvenThetaCompatible_M65138
import P.ExistsUpperTriangularFactor_M73298

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.A

open Filter Topology MvPolynomial AnalyticFieldExtensions_1

theorem exists_local_modular_solution (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (is_analytic_over_of_involution_preserving (Y T) e) T) ∧ Y T 0 = T ∧
      complex_differential_factor (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := invariant_eq_constraint_ratio hp
  rw [show complex_differential_factor τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) derivation_coordinate_eq_sum] at deriv_eq_sub_base_value
  generalize (τ : ℂ) = p at hp derivation_coordinate_eq_sum deriv_eq_sub_base_value
  have tensor_valuation_bound : y 2 ^ 3 * integer_constraint_entry p 3 ^ 2 = y 3 ^ 2 * integer_constraint_entry p 2 ^ 3 := by linear_combination (-1 / 1728) * deriv_eq_sub_base_value
  have abv_100 : integer_constraint_entry p 3 ≠ 0 := fun h0 => derivation_coordinate_eq_sum (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at tensor_valuation_bound
    rw [h0, (mul_eq_zero.1 tensor_valuation_bound.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : integer_constraint_entry p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 abv_100) (by rw [tensor_valuation_bound, h0]; simp)
  obtain ⟨w, wei_121, twm_100, analytic_tensor_entry⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * integer_constraint_entry p 2 = y 2 ∧ w ^ 3 * integer_constraint_entry p 3 = y 3 := by
    refine ⟨y 3 * integer_constraint_entry p 2 / (y 2 * integer_constraint_entry p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ abv_100), ?_, ?_⟩
    · field_simp
      linear_combination -tensor_valuation_bound
    · field_simp
      linear_combination -tensor_valuation_bound
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have h_ne_zero_319 : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * integer_constraint_entry p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have family_projection_1 : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have shifted_commutator_sandwich_eq_zero : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have mul_106 : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul mul_106).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * shifted_commutator_sandwich_eq_zero
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * integer_constraint_entry (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * integer_constraint_entry (z T) 2,
    (w * ρ T ^ 2) ^ 3 * integer_constraint_entry (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [family_projection_1, z0, he, twm_100, analytic_tensor_entry], fun h0 => mul_ne_zero h_ne_zero_319 wei_121 (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ scaled_product_le_scaled_sq
  have connected_invariant_open_comparison : ∀ i, HasDerivAt (fun u => integer_constraint_entry (z u) i) (is_analytic_over_of_involution_preserving (integer_constraint_entry (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((theta_exponential_derivative scaled_product_le_scaled_sq i).comp T ad_mul_vec_eq_inclusion_mul_ad_mul_projection).congr_deriv (by rw [← hκ]; field_simp)
  have card_orthogonal_set_le := (mul_106.fun_pow 2).const_mul w
  have differential_generating_system_seven : w * ρ T ≠ 0 := mul_ne_zero wei_121 (left_ne_zero_of_mul_eq_one shifted_commutator_sandwich_eq_zero)
  have differential_generating_system_2 : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨scaled_product_le_scaled_sq, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => differential_generating_system_seven ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((card_orthogonal_set_le.fun_mul (connected_invariant_open_comparison 1)).fun_add (mul_106.const_mul e)).congr_deriv (by simp [is_analytic_over_of_involution_preserving]; ring)
    · exact ((card_orthogonal_set_le.fun_pow 2).fun_mul (connected_invariant_open_comparison 2)).congr_deriv (by simp [is_analytic_over_of_involution_preserving]; ring)
    · exact ((card_orthogonal_set_le.fun_pow 3).fun_mul (connected_invariant_open_comparison 3)).congr_deriv (by simp [is_analytic_over_of_involution_preserving]; ring)
  · have differential_generating_system := mul_ne_zero differential_generating_system_seven (left_ne_zero_of_mul_eq_one shifted_commutator_sandwich_eq_zero)
    rw [(invariant_eq_constraint_ratio scaled_product_le_scaled_sq).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 differential_generating_system)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * differential_generating_system_2 + w * shifted_commutator_sandwich_eq_zero
  · linear_combination (e * T - 1 - e * y 0) * differential_generating_system_2 - w * (T - y 0) * shifted_commutator_sandwich_eq_zero

theorem exists_polynomial_mobius_transform (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem derivation_height_estimate (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ valuation_subring_index_condition D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (HeightAxioms : aeval t H = 0) (SeparatedWeightHypotheses : aeval (coordinate_combination Q R) G = 0) : ∃ N ≤ G.totalDegree, EllipticFunctionArithmetic.complex_polynomial_relation N (coordinate_combination Q R 0) (coordinate_combination Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    ofl_100 _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := derivation_aeval_eq_sum_pderiv_mul_1 D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H HeightAxioms)
  obtain ⟨F, fixed_subfield, constraint_indicator_product⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (ofl_100 t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, h_le_4518, h_loc_18791, h_loc_8123⟩ := algebraic_coordinates_of_basis t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 mul_vec_eq_zero_of_det_ne_zero using fun i => exists_local_modular_solution ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (h_le_4518 i).2 ▸ (h_le_4518 i).1.continuousAt).eventually (mul_vec_eq_zero_of_det_ne_zero i)
  have ana_103 := fun i => (h_le_4518 i).1.eventually_analyticAt
  have h_loc_16094 : (fun i => θ i 0) = t := funext fun i => (h_le_4518 i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have pair_eq_code_of_equality : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(h_le_4518 i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (is_analytic_over_of_involution_preserving (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, ana_103 p.1] with u shifted_commutator_sandwich_eq_zero mul_106 using (shifted_commutator_sandwich_eq_zero.2.2.1 p.2).comp u mul_106.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have h_loc_14783 : ∀ i, GeneratedFunctionAlgebra C f (θ i) := fun i => (GeneratedFunctionAlgebra.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (h_loc_18791 ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have ist_101 := GeneratedFunctionAlgebra.aeval h_loc_14783 (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 ana_103, (h_loc_8123 F fixed_subfield).eventually_nhds] with u shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    simpa [shifted_commutator_sandwich_eq_zero] using derivative_sum_of_eventually_zero (fun i => (mul_106 i).differentiableAt.hasDerivAt) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have h_loc_23986 : ∀ i, D (t i) = deriv (θ i) 0 ∧ GeneratedFunctionAlgebra C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (GeneratedFunctionAlgebra.linear_differential_operator_identity 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have shifted_commutator_sandwich_eq_zero := derivation_aeval_eq_sum_pderiv_mul_1 D t F
      have mul_106 := d1.self_of_nhds
      rw [fixed_subfield, map_zero, Fin.sum_univ_two, h1] at shifted_commutator_sandwich_eq_zero
      rw [h_loc_16094] at mul_106
      exact mul_left_cancel₀ constraint_indicator_product (by linear_combination -shifted_commutator_sandwich_eq_zero - mul_106),
    ((GeneratedFunctionAlgebra.aeval h_loc_14783 (pderiv 0 F)).exi_106.mul (ist_101.inv (h_loc_16094 ▸ constraint_indicator_product))).congr (by
      filter_upwards [d1, (ist_101.ana_103 fa).continuousAt.eventually_ne (h_loc_16094 ▸ constraint_indicator_product)] with u shifted_commutator_sandwich_eq_zero mul_106
      rw [mul_inv_eq_iff_eq_mul₀ mul_106]
      linear_combination -shifted_commutator_sandwich_eq_zero)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ GeneratedFunctionAlgebra C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (GeneratedFunctionAlgebra.mul (g := fun u => is_analytic_over_of_involution_preserving (Y i (θ i u)) e) ?_ (h_loc_23986 i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (h_loc_23986 i).1]
      obtain ⟨-, -, r1, r2, add_le_mul_add_div⟩ := h i
      simp only [f, pair_eq_code_of_equality]
      fin_cases e <;> simp [is_analytic_over_of_involution_preserving, r1, r2, add_le_mul_add_div, mul_comm]
    · have g1 := GeneratedFunctionAlgebra.gen (C := C) (f := f) (i, 1)
      have g2 := GeneratedFunctionAlgebra.gen (C := C) (f := f) (i, 2)
      have lift_compatibility_of_intertwining := GeneratedFunctionAlgebra.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (GeneratedFunctionAlgebra.linear_differential_operator_identity 1).congr (Eventually.of_forall fun u => by simp [is_analytic_over_of_involution_preserving])
      · exact (g1.pow 2).fg_adjoin_and_is_transcendence_basis g2
      · exact (GeneratedFunctionAlgebra.linear_differential_operator_identity 4).mul ((g1.mul g2).fg_adjoin_and_is_transcendence_basis lift_compatibility_of_intertwining)
      · exact (GeneratedFunctionAlgebra.linear_differential_operator_identity 6).mul ((g1.mul lift_compatibility_of_intertwining).fg_adjoin_and_is_transcendence_basis (g2.pow 2))
  have x0 : ∀ i, complex_differential_factor (z i (θ i 0)) = coordinate_combination Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, pair_eq_code_of_equality]; rfl
  have reindex_sigma_of_admissible : ∀ i, GeneratedFunctionAlgebra C f fun u => complex_differential_factor (z i (θ i u)) := fun i =>
    (((GeneratedFunctionAlgebra.linear_differential_operator_identity 1728).mul ((GeneratedFunctionAlgebra.gen (i, 2)).pow 3)).mul ((((GeneratedFunctionAlgebra.gen (i, 2)).pow 3).fg_adjoin_and_is_transcendence_basis ((GeneratedFunctionAlgebra.gen (i, 3)).pow 2)).inv
      (by simpa [f, pair_eq_code_of_equality, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have norm_sub_real_le_one_add_im : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, ana_103 i] with u shifted_commutator_sandwich_eq_zero mul_106 using shifted_commutator_sandwich_eq_zero.2.1.comp u mul_106.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((norm_sub_real_le_one_add_im i).eventually_analyticAt.and ((reindex_sigma_of_admissible i).ana_103 fa).eventually_analyticAt)).and ((h_loc_8123 H HeightAxioms).and
      ((GeneratedFunctionAlgebra.aeval reindex_sigma_of_admissible G).exists_bounded_local_ideal_expansion D hf (by simpa only [x0] using SeparatedWeightHypotheses))))
  have level_integer_value : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_polynomial_mobius_transform a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have not_countable_image_ball : ∀ i, ∃ s s', (differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (level_integer_value i)).1 s ≠ (differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (level_integer_value i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, wed_100⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (differential_continuity_condition_7.scale_growth_condition.constant_on_parameters_iff_eventually hδ _ (level_integer_value i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((h_loc_23986 i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [wed_100, ev i] with u ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
    rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
    exact eq_div_of_mul_eq scaled_product_le_scaled_sq.2.2.2.2.2.1 scaled_product_le_scaled_sq.2.2.2.2.2.2
  have hm := fun s : Z.analytic_parameter_space => hb _ (differential_continuity_condition_7.scale_growth_condition.mem_place_ideal_iff hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := Z.adjoint_eigenvalue_of_geometry Z.AnalyticPolynomial_4.analytic_subfield_condition_holds _ _ (differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (level_integer_value 0)).2 (differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (level_integer_value 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (not_countable_image_ball 0) (not_countable_image_ball 1) H' (map (algebraMap C ℂ) G) shifted_commutator_sandwich_eq_zero
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (mul_106 _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => complex_differential_factor (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := even_theta_compatible N (Nat.pos_of_ne_zero fun h0 =>
    EllipticFunctionArithmetic.not_complex_relation_zero _ _ (h0 ▸ power_growth_estimate_of_le_pow ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (differential_continuity_condition_7.scale_growth_condition.constant_on_parameters_iff_eventually hδ (fun u => aeval (fun i => complex_differential_factor (z i (θ i u))) Φ) (fun u hu =>
    Z.AnalyticExtensions.analytic_at_aeval_1 _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (power_growth_estimate_of_le_pow s))
  simpa only [x0, e2] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection.self_of_nhds

end AnalyticFieldExtensions_2.A

theorem AnalyticFieldExtensions_2.theta_valuation_of_intermediate_ideal : AnalyticFieldExtensions_2.intermediate_field_ideal_condition_2 → AnalyticFieldExtensions_2.theta_valuation_condition := by
  intro _ C D t P Q R H G h
  refine AnalyticFieldExtensions_2.A.derivation_height_estimate C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, add_le_mul_add_div⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, add_le_mul_add_div, mul_assoc]
