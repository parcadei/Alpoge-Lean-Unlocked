import Mathlib
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteFamily_2

open Metric

noncomputable section

theorem analytic_growth_mono {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : complex_function_growth_condition μ κ ρ f ζ) : complex_function_growth_condition μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖complex_structure_intertwine l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem growth_condition_congr {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : complex_function_growth_condition μ κ ρ f ζ) :
    complex_function_growth_condition μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have exi_115 : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have complex_structure_intertwine_map : ∀ l : ℕ, complex_structure_intertwine l f ζ = complex_structure_intertwine l f' ζ := fun l => by
    unfold EllipticFunctionArithmetic.complex_structure_intertwine
    rw [exi_115.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← complex_structure_intertwine_map l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← complex_structure_intertwine_map l]
  exact hb t ht

theorem coefficient_zero_of_vanishes_on_ball {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : complex_structure_intertwine l f ζ = 0 := by
  have exi_115 : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold EllipticFunctionArithmetic.complex_structure_intertwine
  rw [exi_115.iteratedDeriv_eq l]
  simp

theorem specialization_scale_le_one (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : exists_aeval_compatible_specialization μ κ ≤ 1 := by
  unfold exists_aeval_compatible_specialization
  have h_loc_9582 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end EllipticFunctionArithmetic.A.FiniteFamily_2

namespace EllipticFunctionArithmetic.A

open Metric EllipticFunctionArithmetic.A.FiniteFamily_2

theorem elliptic_differential_criterion_1 (h1 : differential_independence_condition_5) (abv_100 : local_analytic_sublevel_bound_1) (hmono : EllipticFunctionArithmetic.intermediate_field_derivation_condition_1) (h_loc_23147 : EllipticFunctionArithmetic.auxiliary_polynomial_bounds_finite_union) : independent_differentials_bound := by
  intro N g m p hg
  obtain ⟨μ, κ, differential_condition⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set h_mem_1338 := max κ 1 with h_le_1469
  have h_le_1329 : 1 ≤ h_mem_1338 := le_max_right _ _
  obtain ⟨degree_bound_of_mem_box_1, h_le_2747⟩ := abv_100 μ h_mem_1338 m p
  have hθ : 0 < exists_aeval_compatible_specialization μ h_mem_1338 := specialization_bound_pos μ h_mem_1338 h_le_1329
  have h_le_5931 : exists_aeval_compatible_specialization μ h_mem_1338 ≤ 1 := specialization_scale_le_one μ h_mem_1338 h_le_1329
  have hε : 0 < exists_aeval_compatible_specialization μ h_mem_1338 * (1 / 8) / 2 := by positivity
  obtain ⟨t, polynomial_criterion_of_level_bounds, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * degree_bound_of_mem_box_1, ?_⟩
  intro ι _ J _ c w r η hι blo_104 hc eva_108 hr0 hr1 hlt_103 h_le_3447
  let e := htf.toFinset.equivFin
  let exists_maximal_ideal_of_valuation : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have h_mem_2130 : ∀ j, exists_maximal_ideal_of_valuation j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    polynomial_criterion_of_level_bounds (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, AuxiliaryPolynomialBounds c r η (ball (exists_maximal_ideal_of_valuation j) (exists_aeval_compatible_specialization μ h_mem_1338 * (1 / 8) / 2))
      (degree_bound_of_mem_box_1 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have h_loc_8439 := h_mem_2130 j
    rw [mem_closedBall] at h_loc_8439
    have h_subset_88 : ball (exists_maximal_ideal_of_valuation j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply h_le_2747 ι J c (exists_maximal_ideal_of_valuation j) (1 / 8) r η hι blo_104 (by norm_num) ?_ ?_ hr0 hr1 hlt_103 h_le_3447
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have h_mem_989 : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (exists_maximal_ideal_of_valuation j) 0
          nlinarith
        have htd := analytic_growth_mono (by norm_num) (le_max_left κ 1) (differential_condition (w a α) hz ζ h_mem_989)
        refine growth_condition_congr isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at h_mem_989
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_subset_88 hz')]
        exact hz z (h_subset_88 hz')
    · intro a
      obtain ⟨α, q, hq, h_ne_zero_80⟩ := eva_108 a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have h_mem_989 : exists_maximal_ideal_of_valuation j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, dependent_of_height_axioms, -⟩ := differential_condition (w a α) hz (exists_maximal_ideal_of_valuation j) h_mem_989
      by_contra szp_100
      push Not at szp_100
      apply dependent_of_height_axioms
      refine coefficient_zero_of_vanishes_on_ball (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_subset_88 hz')]
      exact szp_100 z hz'
  have hU := h_loc_23147 ι J c r η htf.toFinset.card (fun j => ball (exists_maximal_ideal_of_valuation j) (exists_aeval_compatible_specialization μ h_mem_1338 * (1 / 8) / 2))
    (fun _ => degree_bound_of_mem_box_1 * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end EllipticFunctionArithmetic.A
