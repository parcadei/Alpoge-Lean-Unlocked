import Mathlib
import P.ExistsPolynomialSpecialization_M38989
import P.AuxiliaryPolynomialBoundsMono_M16718
import P.GrowthConditionCongr_M25400
import P.IsOpenMatrixCompatibility_M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteFamily_2

open Metric EllipticFunctionArithmetic.A.FiniteCombinatorics

noncomputable section

theorem abs_re_im_sub_lt_of_mem_ball {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem ball_subset_upper_half_plane {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ matrix_point_compatibility := fun z hz => by
  have := (abs_re_im_sub_lt_of_mem_ball hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def complex_region (mixed_anticommutator_eq_scaled_delta : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ mixed_anticommutator_eq_scaled_delta ≤ u.im ∧ u.im ≤ mixed_anticommutator_eq_scaled_delta + 1}

theorem complex_region_is_compact (mixed_anticommutator_eq_scaled_delta : ℝ) : IsCompact (complex_region mixed_anticommutator_eq_scaled_delta) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|mixed_anticommutator_eq_scaled_delta| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |mixed_anticommutator_eq_scaled_delta| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases mixed_anticommutator_eq_scaled_delta <;> linarith
    linarith

theorem finite_family_analytic_sublevel_bound (abv_100 : local_analytic_sublevel_bound_1) (h7 : derivative_rank_condition_1) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ matrix_point_compatibility, c a u α = weighted_complex_sum g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ matrix_point_compatibility, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ frame_residual mixed_anticommutator_eq_scaled_delta : ℝ,
      AuxiliaryPolynomialBounds c r η (R ∩ {u | frame_residual ≤ u.im ∧ u.im ≤ mixed_anticommutator_eq_scaled_delta})
        ((max (mixed_anticommutator_eq_scaled_delta - frame_residual) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, h_loc_9734⟩ := h7 N δ g hg
  set h_mem_1338 := max κ 1 with h_le_1469
  have h_le_1329 : 1 ≤ h_mem_1338 := le_max_right _ _
  obtain ⟨degree_bound_of_mem_box_1, h_le_2747⟩ := abv_100 μ h_mem_1338 m p
  have hθ : 0 < exists_aeval_compatible_specialization μ h_mem_1338 := specialization_bound_pos μ h_mem_1338 h_le_1329
  have h_le_5931 : exists_aeval_compatible_specialization μ h_mem_1338 ≤ 1 := specialization_scale_le_one μ h_mem_1338 h_le_1329
  have hε : 0 < exists_aeval_compatible_specialization μ h_mem_1338 * (1 / 4) / 2 := by positivity
  obtain ⟨t, polynomial_criterion_of_level_bounds, htf, hcov⟩ := finite_cover_balls_of_compact (complex_region_is_compact 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * degree_bound_of_mem_box_1) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι blo_104 hc eva_108 hr0 hr1 hlt_103 h_le_3447 frame_residual mixed_anticommutator_eq_scaled_delta
  have exh_100 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hlt_103]; linarith)
  have h_le_7275 : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ h_loc_1633 ∈ R, AuxiliaryPolynomialBounds c r η (ball h_loc_1633 (exists_aeval_compatible_specialization μ h_mem_1338 * (1 / 4) / 2))
      (degree_bound_of_mem_box_1 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro h_loc_1633 prime_measure_eq_1
    obtain ⟨h_loc_4746, h_loc_16212, has_fderiv_at_im_of_has_deriv_at⟩ := prime_measure_eq_1
    have h_subset_88 : ball h_loc_1633 (3 * (1 / 4)) ⊆ matrix_point_compatibility := ball_subset_upper_half_plane (by linarith)
    apply h_le_2747 ι J c h_loc_1633 (1 / 4) r η hι blo_104 (by norm_num) ?_ ?_ hr0 hr1 hlt_103 h_le_3447
    · intro a α
      by_cases hz : ∃ u ∈ matrix_point_compatibility, weighted_complex_sum g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := abs_re_im_sub_lt_of_mem_ball hζ
        rw [abs_lt] at hr hi
        have h_mem_338 : ζ ∈ LieRepresentationData := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := complex_differentiability _ _ _ _ _ _ _ (h_loc_9734 (w a α) hz ζ h_mem_338) le_rfl (le_max_left κ 1)
        refine growth_condition_congr EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility (by norm_num) (ball_subset_upper_half_plane ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := h_mem_338.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_subset_88 hz')]
        exact hz z (h_subset_88 hz')
    · intro a
      obtain ⟨α, u, hu, h_ne_zero_268⟩ := eva_108 a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ matrix_point_compatibility, weighted_complex_sum g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have h_mem_338 : h_loc_1633 ∈ LieRepresentationData := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, dependent_of_height_axioms, -⟩ := h_loc_9734 (w a α) hz h_loc_1633 h_mem_338
      by_contra szp_100
      push Not at szp_100
      apply dependent_of_height_axioms
      refine coefficient_zero_of_vanishes_on_ball (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_subset_88 hz')]
      exact szp_100 z hz'
  have height_bound_scaled_monomial : ∀ mixed_anticommutator_eq_scaled_delta : ℝ, 1 ≤ mixed_anticommutator_eq_scaled_delta → AuxiliaryPolynomialBounds c r η (complex_region mixed_anticommutator_eq_scaled_delta)
      (max ((htf.toFinset.card : ℝ) * degree_bound_of_mem_box_1) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro mixed_anticommutator_eq_scaled_delta hy1
    let e := htf.toFinset.equivFin
    let exists_maximal_ideal_of_valuation : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((mixed_anticommutator_eq_scaled_delta - 1 : ℝ) : ℂ) * Complex.I
    have h_mem_2130 : ∀ j, exists_maximal_ideal_of_valuation j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := polynomial_criterion_of_level_bounds (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [exists_maximal_ideal_of_valuation] <;> linarith
    have hU := elliptic_finite_family_property ι J c r η htf.toFinset.card
      (fun j => ball (exists_maximal_ideal_of_valuation j) (exists_aeval_compatible_specialization μ h_mem_1338 * (1 / 4) / 2))
      (fun _ => degree_bound_of_mem_box_1 * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (exists_maximal_ideal_of_valuation j) (h_mem_2130 j))
    refine auxiliary_polynomial_bounds_mono_1 c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have coordinate_height_bound_one : z - ((mixed_anticommutator_eq_scaled_delta - 1 : ℝ) : ℂ) * Complex.I ∈ complex_region 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov coordinate_height_bound_one)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((mixed_anticommutator_eq_scaled_delta - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * degree_bound_of_mem_box_1) 0
      nlinarith
  obtain ⟨S, hS, h_loc_22687⟩ := exists_finset_floor_div 1 frame_residual mixed_anticommutator_eq_scaled_delta one_pos
  have := auxiliary_bounds_of_fibers c r η (R ∩ {u | frame_residual ≤ u.im ∧ u.im ≤ mixed_anticommutator_eq_scaled_delta}) (fun u => ⌊u.im / 1⌋) S
    (max (mixed_anticommutator_eq_scaled_delta - frame_residual) 0 + 2) (max ((htf.toFinset.card : ℝ) * degree_bound_of_mem_box_1) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => h_loc_22687 u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine auxiliary_polynomial_bounds_mono_1 c r η (height_bound_scaled_monomial (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end EllipticFunctionArithmetic.A.FiniteFamily_2
