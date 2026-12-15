import Mathlib
import P.CoefficientPropertyOfFiniteExpansion_M36236

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K.ContinuousDerivative_3

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem controlled_moving_frame_mono {C : ScaledLaurentMonomialData X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : ControlledMovingFrame C α ξ) (hα : α ≤ α') :
    ControlledMovingFrame C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.homogeneous_dehomogenization_bound
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem differential_family_estimate_2 (h1 : coordinate_field) (h_loc_13632 : smooth_action_condition_2) (h2b : differential_order_extension_from_graph) (h_lt_1297 : controlled_differential_factorization_prod_map) (h_loc_20182 : differentiability_condition_46) (h5 : EffectiveFiberHypotheses) (C : ScaledLaurentMonomialData X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (h_subset_84 : differential_valuation_family_bound C b) (hN : ControlledMovingFrame C α ξ) (hFI : ControlledDifferentialFactorization C α ξ K c) (hF : differential_order_condition_1 C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (is_admissible_complex_vector : Set X) (hKc : IsCompact is_admissible_complex_vector) (hKU : is_admissible_complex_vector ⊆ C.U)
    (hlo_158 : ∀ x ∈ C.U, F' x = 0 → x ∈ is_admissible_complex_vector)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' h_arg_14523 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (h_arg_14523 t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(h_arg_14523 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, h_loc_13164, hμ, hA, hg, h_loc_8305⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, h_le_2284⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => differential_order_directional_derivative h1 hN hF e)).2 hdim
  obtain ⟨N, h_loc_22791⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have h_le_8731 : 2 * α ≤ N := by rw [h_loc_22791]; nlinarith
  have h_le_409 : differential_order_condition_1 C (6 * N) t := differential_order_mono_1 ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [h_loc_22791]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have adj_101 : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (h_le_2284 x).1
  have h_ne_zero_976 : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (h_le_2284 x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have h_le_675 : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    h_ne_zero_976 x hx (hinj x (hE x hx).1 _ (adj_101 x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, h_mem_758⟩ := exists_linear_function_nonzero_derivatives h1 hN T E fun x hx => ⟨(hE x hx).1, h_ne_zero_976 x hx⟩
  obtain ⟨l, -, -, hl⟩ := projection_of_general_position E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact h_le_675 x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have h_mem_2379 : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have h_loc_18871 : differential_order_condition_1 C (7 * N) a := by
    have e1 : differential_order_condition_1 C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA h_le_409
    exact differential_order_mono_1 ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set IsTraceDualFrame : X → ℝ := fun x => fderiv ℝ u x (T x) with h_loc_14607
  set bounded_transcendence_basis_and_generators : X → ℂ := fun x => fderiv ℝ a x (T x) with h_loc_21159
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with h_loc_2606
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have h_loc_12074 : GeneratedDegreeBound C (8 * N) IsTraceDualFrame := .mono (by omega) ((hR _ _).1 (differential_order_fderiv_apply h1 hN (norm_bound_of_generated_degree h1 hu) h_le_409))
  have h_loc_8326 : ∀ i, GeneratedDegreeBound C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (differential_order_fderiv_apply h1 hN (norm_bound_of_generated_degree h1 (hg i).1) h_le_409))
  have h_loc_18611 : differential_order_condition_1 C (14 * N) bounded_transcendence_basis_and_generators := differential_order_mono_1 (differential_order_fderiv_apply h1 hN h_loc_18871 h_le_409) (by omega)
  obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := (hC _ _).1 h_loc_18871
  obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := (hC _ _).1 h_loc_18611
  obtain ⟨rational_matrix_prime_condition, h_ne_zero_1238⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (norm_bound_of_generated_degree h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (bounded_transcendence_basis_and_generators x).im + (-1) * ((a x).im * (bounded_transcendence_basis_and_generators x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * IsTraceDualFrame x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, hlt_103, h_le_3447, hη⟩ := projection_of_general_position (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -IsTraceDualFrame y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (h_mem_2379 x hy1)) (h_mem_758 x hy1))
      · exact neg_ne_zero.2 (h_mem_758 x hy1))
    (1 / (2 * (|rational_matrix_prime_condition| + 1) * (k + 1))) (by positivity)
  have h_le_7318 : 2 * η * |rational_matrix_prime_condition| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at h_le_3447
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => IsTraceDualFrame x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * IsTraceDualFrame x) with hP
  have h_loc_18133 : GeneratedDegreeBound C (M ^ 7) P := by
    have p1 : GeneratedDegreeBound C (22 * N) ψ := .mono (by omega) (generated_degree_add_smul (.mul harnack_imaginary_part has_deriv_at_linear_mul_difference) (.mul polynomial_differentiation exists_normalized_moment_derivative) (-1))
    have p2 : GeneratedDegreeBound C (22 * N) χ := .mono (by omega) (.mul (.add (.mul harnack_imaginary_part harnack_imaginary_part) (.mul polynomial_differentiation polynomial_differentiation)) h_loc_12074)
    refine .mono ?_ (.mul (.mul (.mul h_loc_12074 harnack_imaginary_part) (generated_degree_add_smul p1 p2 (-η)))
      (generated_degree_bound_prod fun i => generated_degree_add_smul (h_loc_8326 i) h_loc_12074 (-η)))
    have h_loc_18083 : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [h_loc_22791]; ring
  have h_ne_zero_828 : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (h_mem_758 x hx) (h_mem_2379 x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have h_le_1338 : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have h_le_3513 : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have h_le_6932 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : ControlledMovingFrame (C.exists_column_choice_for_det_product P) (M ^ 8) ξ :=
    controlled_moving_frame_mono ((h_lt_1297 X X C α ξ hα2 hN).1 _ P h_loc_18133).1 (by omega)
  have h_loc_4100 : prime_transform_condition (C.exists_column_choice_for_det_product P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (h_loc_13632 X X (C.exists_column_choice_for_det_product P) (C.exists_column_choice_for_det_product P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P h_loc_18133 h_subset_84) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(differentiable_at_of_order h1 hS hF hx).fderiv_prodMk (differentiable_at_of_order h1 hS (norm_bound_of_generated_degree h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → IsTraceDualFrame x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * IsTraceDualFrame x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have h_loc_20694 : regular_on (C.exists_column_choice_for_det_product P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (differential_order_closure hF
      (differential_order_mono_1 (norm_bound_of_generated_degree h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have exc_101 : t x ≠ 0 := fun h => hD (by simp [h_loc_14607, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((h_le_2284 x).2.2 exc_101)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / IsTraceDualFrame x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, adj_101, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / IsTraceDualFrame x * IsTraceDualFrame x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.exists_column_choice_for_det_product P) (M ^ 8) _ ξ F' u E hN2 h_loc_4100
    (fun l => generated_degree_bound_extend P (.mono (by omega) (hF l))) h_loc_20694 fun x hx =>
      ⟨⟨(hE x hx).1, h_ne_zero_828 x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings s hs).1, (exists_ad_nilpotent_eigenvector_of_row_pairings s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (IsTraceDualFrame (σ j s))⁻¹ • T (σ j s) with hζ
  have has_deriv_at_radial_eval : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (h_loc_20182 X _ _ _ h_loc_20694).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (h_loc_20694.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, adj_101, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ coordinate_height_bound_one
  obtain ⟨h_arg_14523, Φ, Φ', h_loc_7630⟩ := derivative_estimate_on_open_interval (a0 j) (a1 j) K |rational_matrix_prime_condition| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => IsTraceDualFrame (σ j s)) (fun s => fderiv ℝ IsTraceDualFrame (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) hlt_103.le (inv_ne_zero hw0) h_le_7318 fun s hs => by
      obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := hPx _ e2
      refine ⟨(h_loc_13164.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (has_deriv_at_radial_eval s hs),
        (differentiable_at_of_order h1 hS h_loc_18871 e1).hasFDerivAt.comp_hasDerivAt s (has_deriv_at_radial_eval s hs),
        (differentiable_at_of_order h1 hS (norm_bound_of_generated_degree h1 h_loc_12074) e1).hasFDerivAt.comp_hasDerivAt s (has_deriv_at_radial_eval s hs),
        (hμ _ e1).1, p2, p1, h_loc_8305 _ e1 _, ?_, ?_, fun i => ⟨(differentiable_at_of_order h1 hS (norm_bound_of_generated_degree h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (has_deriv_at_radial_eval s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply projection_eq_of_bracket_eq_zero
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (IsTraceDualFrame (σ j s))⁻¹ • bounded_transcendence_basis_and_generators (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := h_ne_zero_1238 _ (hlo_158 _ e1 spe_100)
        rw [finite_prime_condition_of_max_valuation_diff, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply transpose_mul_form_eq_form_mul i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (IsTraceDualFrame (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (IsTraceDualFrame (σ j s) : ℂ), h_arg_14523, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := h_loc_7630 s hs
  obtain ⟨e1, e2, -, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings s (Ioo_subset_Icc_self hs)
  refine ⟨?_, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (has_deriv_at_radial_eval s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (IsTraceDualFrame (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end ContinuousDifferentiability_1.K.ContinuousDerivative_3
