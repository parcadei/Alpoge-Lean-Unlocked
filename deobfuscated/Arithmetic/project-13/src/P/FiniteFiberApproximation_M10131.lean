module

public import P.HalfSupportIntegralEqRange_M85615
import P.BlockInclusionsTransposeRecover_M76324

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousIntegral
variable {K K' : Set double_block_equiv} {p : double_block_equiv}

theorem integral_lt_of_directional_gap (h : K' ⊆ K) (eva_108 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : ultrametric_theta_torsion_criterion K' θ < ultrametric_theta_torsion_criterion K θ) : witt_lift_binary_variable_weight K' < witt_lift_binary_variable_weight K := by
  have hper : Function.Periodic (fun θ => ultrametric_theta_torsion_criterion K θ - ultrametric_theta_torsion_criterion K' θ) (2 * Real.pi) :=
    (FiniteIntegration_1.theta_torsion_periodic K).sub (FiniteIntegration_1.theta_torsion_periodic K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (continuous_of_bounded_set (hK.subset h)).continuousOn (continuous_of_bounded_set hK).continuousOn
    (fun θ _ => FiniteIntegration_1.ultrametric_theta_criterion_mono h eva_108 hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold witt_lift_binary_variable_weight
  linarith

def weighted_order_bound (K : Set double_block_equiv) (p : double_block_equiv) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * block_angle_weight θ q + η * dist q p ^ 2 ≤ ρ * block_angle_weight θ p

theorem weighted_order_bound.integral_lt_of_remove_ball (hp : weighted_order_bound K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (eva_108 : (K \ Metric.ball p r).Nonempty) : witt_lift_binary_variable_weight (K \ Metric.ball p r) < witt_lift_binary_variable_weight K := by
  obtain ⟨h_loc_21698, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have h_le_8549 : ∀ q ∈ K \ Metric.ball p r, ρ * block_angle_weight θ q + η * r ^ 2 ≤ ρ * block_angle_weight θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have weight_difference_bound : 0 < η * r ^ 2 := by positivity
  have h_loc_17569 : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := eva_108
    linarith [h_le_8549 q hq]
  refine integral_lt_of_directional_gap Set.sdiff_subset eva_108 hK (θ := θ) ?_
  have hle : ultrametric_theta_torsion_criterion (K \ Metric.ball p r) θ ≤ block_angle_weight θ p - η * r ^ 2 / ρ := FiniteIntegration_1.torsion_bound_of_weight_bound eva_108 fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ h_loc_17569]
    linarith [h_le_8549 q hq]
  linarith [FiniteIntegration_1.theta_value_le_uniform_bound hK h_loc_21698 θ, div_pos weight_difference_bound h_loc_17569]

private theorem exists_polar_block_coordinates (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : double_block_equiv, ρ * block_angle_weight θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [block_angle_weight]
  linear_combination q 0 * h1 + q 1 * h2

private theorem exposed_of_quadratic_max (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, block_angle_weight θ q + η * ‖q‖ ^ 2 ≤ block_angle_weight θ p + η * ‖p‖ ^ 2) : weighted_order_bound K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := exists_polar_block_coordinates (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [FiniteIntegration_1.lp_norm_sq_eq_integral, FiniteIntegration_1.lp_norm_sq_eq_integral, block_angle_weight, block_angle_weight] at hq'
  rw [hφ, hφ, dist_eq_norm, FiniteIntegration_1.lp_norm_sq_eq_integral, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem exists_finite_exposed_approximation (hK : IsCompact K) (eva_108 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset double_block_equiv, P.Nonempty ∧ (∀ p ∈ P, weighted_order_bound K p) ∧ witt_lift_binary_variable_weight K - ε ≤ witt_lift_binary_variable_weight P := by
  obtain ⟨R, hlo_118, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have prime_bound_le : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, weighted_order_bound K p ∧ ultrametric_theta_torsion_criterion K θ ≤ block_angle_weight θ p + δ := fun θ => by
    have hc : Continuous fun q : double_block_equiv => block_angle_weight θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (FiniteIntegration_1.continuous_block_angle_weight θ).fun_add (by fun_prop)
    obtain ⟨p, hp, h_loc_6878⟩ := hK.exists_isMaxOn eva_108 hc.continuousOn
    refine ⟨p, exposed_of_quadratic_max hp hη h_loc_6878, FiniteIntegration_1.torsion_bound_of_weight_bound eva_108 fun q hq => ?_⟩
    have h1 : block_angle_weight θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ block_angle_weight θ p + δ / R ^ 2 * ‖p‖ ^ 2 := h_loc_6878 hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | weighted_order_bound K p} := hK.isBounded.subset fun p hp => hp.1
  have h_le_3214 : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight {p | weighted_order_bound K p} + Real.pi * δ := FiniteIntegration_1.support_integral_le_add_pi_mul hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [FiniteIntegration_1.block_angle_weight_zero]
    linarith [FiniteIntegration_1.theta_value_le_uniform_bound hE hp θ]
  obtain ⟨P, h_ne_107, hP, h_arg_10833⟩ := exists_finite_approximation hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at h_le_3214
  exact ⟨P, h_ne_107, fun p hp => hP hp, by linarith⟩

variable {B : Type} [Fintype B]

structure FiniteFiberApproximation (K : B → Set double_block_equiv) (ε : ℝ) (P : B → Finset double_block_equiv) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  gamma_pos_1 : 0 < γ₀
  mem : ∀ b, (P b : Set double_block_equiv) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ witt_lift_binary_variable_weight (K b) - ε ≤ witt_lift_binary_variable_weight (P b)
  exists_uniform_weight_relation : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  field_tower_derivation_property_of_uniformity : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem eventually_mul_le_right (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem exists_finite_fiber_approximation (K : B → Set double_block_equiv) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, FiniteFiberApproximation K ε P r γ₀ := by
  classical
  choose P₀ eva_108 h_loc_19495 h_le_3214 using fun b => exists_finite_exposed_approximation (hK b).2 (hK b).1 hε
  let P : B → Finset double_block_equiv := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ weighted_order_bound (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, h_loc_19495 b p (by simpa [P, hb] using hp)⟩
  have h_gt_2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => eventually_mul_le_right 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [eventually_mul_le_right 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, rea_104, hlo_128⟩, hr⟩ := ((h_gt_2.and (hout.and
    (eventually_mul_le_right ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have weight_difference_bound : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      eventually_mul_le_right 2 (sub_pos.2 ((hP b p hp).2.integral_lt_of_remove_ball (hK b).2.isBounded hr (rea_104 b p hp)))
  obtain ⟨γ₀, hγ, h_ne_zero_669⟩ := (weight_difference_bound.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, h_ne_zero_669, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, rea_104, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨eva_108 b, h_le_3214 b⟩

theorem FiniteFiberApproximation.exists_finite_fiber_cover {K : B → Set double_block_equiv} {ε r γ₀ : ℝ} {P : B → Finset double_block_equiv} (h : FiniteFiberApproximation K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset double_block_equiv) (hS : ∀ b, (S b : Set double_block_equiv) ⊆ K b) (b : B) :
    ∃ V : Finset double_block_equiv, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set double_block_equiv) ⊆ K b ∧ witt_lift_binary_variable_weight (K b) - γ₀ ≤ witt_lift_binary_variable_weight V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, h_loc_1298, hN, h_arg_5505⟩ := exists_finite_approximation (hK b).2.isBounded (hK b).1 h.gamma_pos_1
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, h_loc_1298.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, h_arg_5505.trans (bounded_set_bound_mono (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end Ari_102.FiniteConfigurations.ContinuousIntegral
