import Mathlib
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.ContinuousDerivative_2

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def ArithmeticConvexChart {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * complex_structure_intertwine l (g j) p.1

def transform_lift_condition_1 {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖ArithmeticConvexChart g l p‖

theorem differentiable_on_linear_combination {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem complex_structure_intertwine_sum {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_mem_2487 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    complex_structure_intertwine l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * complex_structure_intertwine l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn h_mem_2487).contDiffAt (h_mem_2487.mem_nhds hζ)
  unfold complex_structure_intertwine
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem continuous_on_complex_intertwiner {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_mem_2487 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => complex_structure_intertwine l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd h_mem_2487).iterated_deriv l
  simp only [complex_structure_intertwine, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem continuous_on_arithmetic_convex_chart {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_mem_2487 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (ArithmeticConvexChart g l) (Ω ×ˢ Set.univ) := by
  unfold ArithmeticConvexChart
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (continuous_on_complex_intertwiner g Ω h_mem_2487 hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem continuous_on_transform_lift {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (h_mem_2487 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (transform_lift_condition_1 g μ) (Ω ×ˢ Set.univ) := by
  unfold transform_lift_condition_1
  apply continuousOn_finsetSum
  intro l _
  exact (continuous_on_arithmetic_convex_chart g Ω h_mem_2487 hg l).norm

theorem exists_nonzero_intertwiner {f : ℂ → ℂ} {Ω : Set ℂ} (h_mem_2487 : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (eva_108 : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, complex_structure_intertwine l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold complex_structure_intertwine at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have exi_115 : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd h_mem_2487).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) exi_115
  obtain ⟨u, hu, hfu⟩ := eva_108
  exact hfu (h0 hu)

theorem exists_quartic_duplication_matrix {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (h_mem_2487 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖ArithmeticConvexChart g l (ζ, v)‖ := by
  have h_subset_14 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ transform_lift_condition_1 g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (continuous_on_transform_lift g Ω h_mem_2487 hg μ).isOpen_inter_preimage (h_mem_2487.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : transform_lift_condition_1 g a p ≤ transform_lift_condition_1 g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, wed_100⟩
    obtain ⟨l, hl⟩ := exists_nonzero_intertwiner h_mem_2487 hc (differentiable_on_linear_combination g Ω hg v) (hSn v wed_100) (hb ζ hζ)
      (by linarith)
    rw [complex_structure_intertwine_sum g Ω h_mem_2487 hg l v (h_subset_14 hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨h_subset_14 hζ, trivial⟩, ?_⟩
    show 0 < transform_lift_condition_1 g l (ζ, v)
    have h2 : 0 < ‖ArithmeticConvexChart g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖ArithmeticConvexChart g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | eva_108
  · refine ⟨μ, 1, one_pos, fun ζ hζ v wed_100 => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ wed_100
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, stable_subspace_of_commuting_span⟩ := (hK.prod hS).exists_isMinOn eva_108
    ((continuous_on_transform_lift g Ω h_mem_2487 hg μ).mono (Set.prod_mono h_subset_14 (Set.subset_univ _)))
  have hpos : 0 < transform_lift_condition_1 g μ p0 := (hμ hp0).2
  refine ⟨μ, transform_lift_condition_1 g μ p0 / (μ + 1), by positivity, fun ζ hζ v wed_100 => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : transform_lift_condition_1 g μ (ζ, v) < transform_lift_condition_1 g μ p0 := by
    calc transform_lift_condition_1 g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖ArithmeticConvexChart g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), transform_lift_condition_1 g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = transform_lift_condition_1 g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 stable_subspace_of_commuting_span _ (Set.mk_mem_prod hζ wed_100)) (not_le.2 h1)

theorem exists_uniform_ball_bound {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have h_loc_3919 : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono h_loc_3919).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have backward_orbit_weight_2 : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t backward_orbit_weight_2
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem holomorphic_family_compact_estimate {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (h_mem_2487 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (h_le_5827 : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      complex_structure_intertwine l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖complex_structure_intertwine l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖complex_structure_intertwine l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have h_subset_14 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, polynomial_span_condition_holds⟩
    refine hC v polynomial_span_condition_holds ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := exists_quartic_duplication_matrix g Ω K ρ h_mem_2487 hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := exists_uniform_ball_bound g Ω K ρ hg hK hρ hb
  have h_lt_976 : 0 < ρ ^ μ := pow_pos hρ μ
  have val_151 : 0 ≤ 1 / δ := by positivity
  have valuation_condition_of_analytic_hypotheses : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c h_loc_19548 hc0 ζ hζ
  have homogeneous_pred : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have h_loc_18885 : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast homogeneous_pred.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have h_mem_1839 : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ h_loc_19548⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos homogeneous_pred]
    field_simp
  have h_loc_15872 : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ h_loc_18885]
  obtain ⟨l, h_loc_14564, hl⟩ := hμ ζ hζ c' h_mem_1839
  have complex_structure_intertwine_map : complex_structure_intertwine l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * complex_structure_intertwine l (g j) ζ := by
    rw [complex_structure_intertwine_sum g Ω h_mem_2487 hg l c (h_subset_14 hζ)]
    conv_lhs => rw [h_loc_15872]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖complex_structure_intertwine l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖ArithmeticConvexChart g l (ζ, c')‖ := by
    rw [complex_structure_intertwine_map, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos homogeneous_pred]
    rfl
  have ha : 0 < ‖ArithmeticConvexChart g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, h_loc_14564, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖ArithmeticConvexChart g l (ζ, c')‖ := mul_pos homogeneous_pred ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have h_le_5360 : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le h_le_5827 h_loc_14564
    have h_loc_22556 : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖ArithmeticConvexChart g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ h_le_5360 h_lt_976.le (by positivity)
          exact mul_le_mul h_loc_22556 (mul_le_mul_of_nonneg_left hl homogeneous_pred.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖ArithmeticConvexChart g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖ArithmeticConvexChart g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end EllipticFunctionArithmetic.A.ContinuousDerivative_2

namespace EllipticFunctionArithmetic.A

open Metric Filter Topology

theorem finite_differential_criterion : differential_independence_condition_5 := by
  intro N g Ω K ρ h_mem_2487 hc hg hK hρ h_le_5827 hb
  have h_subset_14 : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, h_le_4505⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c h_loc_19548 hc0
    by_contra h
    push_neg at h
    have exists_det_difference_representation : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨exists_det_difference_representation, h_loc_19548⟩
    rw [h_le_4505.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, h_loc_3471⟩ := ContinuousDerivative_2.holomorphic_family_compact_estimate g Ω K ρ h_mem_2487 hc hg hK hρ h_le_5827 hb C hC
  refine ⟨μ, κ, fun v wed_100 ζ hζ => ?_⟩
  obtain ⟨w, hw, c, h_loc_19548, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [h_le_4505.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, eva_108⟩ := wed_100
    apply eva_108
    rw [heq u hu]
    simp
  obtain ⟨l, h_loc_14564, eva_108, noe_100, -⟩ := h_loc_3471 c h_loc_19548 hc0 ζ hζ
  have exi_115 : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [h_mem_2487.mem_nhds (h_subset_14 hζ)] with u hu using heq u hu
  have h_loc_14304 : complex_structure_intertwine l (fun u => ∑ j, v j * g j u) ζ = complex_structure_intertwine l (fun u => ∑ j, c j * g j u) ζ := by
    unfold complex_structure_intertwine
    rw [exi_115.iteratedDeriv_eq l]
  refine ⟨hκ, (ContinuousDerivative_2.differentiable_on_linear_combination g Ω hg v).mono (hb ζ hζ), l, h_loc_14564, h_loc_14304 ▸ eva_108, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [h_loc_14304, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact noe_100 t ht

theorem differential_independence_holds_1 : prime_power_differential_independence_condition := by
  intro N g Ω K ρ h_mem_2487 hc hg hK hρ h_le_5827 hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have abv_100 := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact abv_100 j
  obtain ⟨μ, κ, hκ, h_loc_3471⟩ := ContinuousDerivative_2.holomorphic_family_compact_estimate g Ω K ρ h_mem_2487 hc hg hK hρ h_le_5827 hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases wed_100 : v = 0
  · refine ⟨fun h => absurd wed_100 h, 0, Nat.zero_le _, ?_⟩
    rw [wed_100, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, h_loc_14564, eva_108, noe_100, hn⟩ := h_loc_3471 v Submodule.mem_top wed_100 ζ hζ
    exact ⟨fun _ => ⟨hκ, (ContinuousDerivative_2.differentiable_on_linear_combination g Ω hg v).mono (hb ζ hζ), l, h_loc_14564, eva_108, noe_100⟩,
      l, h_loc_14564, hn⟩

end EllipticFunctionArithmetic.A
