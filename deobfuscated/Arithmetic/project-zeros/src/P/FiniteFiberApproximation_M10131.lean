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
  obtain ⟨y, hy, h_loc_9721⟩ :=
    ((FiniteIntegration_1.theta_torsion_periodic K).sub (FiniteIntegration_1.theta_torsion_periodic K')).exists_mem_Ico₀
      Real.two_pi_pos θ
  simp only [Pi.sub_apply] at h_loc_9721
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos (continuous_of_bounded_set (hK.subset h)).continuousOn (continuous_of_bounded_set hK).continuousOn
    (fun x _ => FiniteIntegration_1.ultrametric_theta_criterion_mono h eva_108 hK x) ⟨y, Set.Ico_subset_Icc_self hy, by linarith⟩
  unfold witt_lift_binary_variable_weight; linarith

def weighted_order_bound (K : Set double_block_equiv) (p : double_block_equiv) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧
    ∀ q ∈ K, ρ * block_angle_weight θ q + η * dist q p ^ 2 ≤ ρ * block_angle_weight θ p

theorem weighted_order_bound.integral_lt_of_remove_ball (hp : weighted_order_bound K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (eva_108 : (K \ Metric.ball p r).Nonempty) : witt_lift_binary_variable_weight (K \ Metric.ball p r) < witt_lift_binary_variable_weight K := by
  obtain ⟨h_loc_21698, ρ, θ, η, hρ, hη, hq⟩ := hp
  obtain ⟨q₀, hq₀⟩ := eva_108
  have hd : ∀ q ∈ K \ Metric.ball p r, ρ * block_angle_weight θ q + η * r ^ 2 ≤ ρ * block_angle_weight θ p :=
    fun q h_loc_11889 => by
      have h1 : r ≤ dist q p := not_lt.1 h_loc_11889.2
      nlinarith [hq q h_loc_11889.1, mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr.le h1) hη.le]
  have h_loc_17569 : 0 < ρ := hρ.lt_of_ne fun h0 => by
    subst h0; linarith [hd q₀ hq₀, mul_pos hη (pow_pos hr 2)]
  refine integral_lt_of_directional_gap Set.sdiff_subset ⟨q₀, hq₀⟩ hK (θ := θ) ?_
  calc ultrametric_theta_torsion_criterion (K \ Metric.ball p r) θ ≤ block_angle_weight θ p - η * r ^ 2 / ρ :=
        FiniteIntegration_1.torsion_bound_of_weight_bound ⟨q₀, hq₀⟩ fun q h_loc_11889 => by
          refine le_of_mul_le_mul_left ?_ h_loc_17569
          rw [mul_sub, mul_div_cancel₀ _ h_loc_17569.ne']
          linarith [hd q h_loc_11889]
    _ < block_angle_weight θ p := by linarith [div_pos (by positivity : 0 < η * r ^ 2) h_loc_17569]
    _ ≤ ultrametric_theta_torsion_criterion K θ := FiniteIntegration_1.theta_value_le_uniform_bound hK h_loc_21698 θ

private theorem exposed_of_quadratic_max (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, block_angle_weight θ q + η * ‖q‖ ^ 2 ≤ block_angle_weight θ p + η * ‖p‖ ^ 2) : weighted_order_bound K p := by
  obtain ⟨ρ, φ, hρ, ha, hb⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ ρ * Real.cos φ = Real.cos θ + 2 * η * p 0 ∧
      ρ * Real.sin φ = Real.sin θ + 2 * η * p 1 :=
    ⟨_, _, norm_nonneg _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg ⟨_, _⟩⟩
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [block_angle_weight, PiLp.sub_apply, dist_eq_norm, FiniteIntegration_1.lp_norm_sq_eq_integral] at h1 ⊢
  linear_combination h1 + (q 0 - p 0) * ha + (q 1 - p 1) * hb

theorem exists_finite_exposed_approximation (hK : IsCompact K) (eva_108 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset double_block_equiv, P.Nonempty ∧ (∀ p ∈ P, weighted_order_bound K p) ∧ witt_lift_binary_variable_weight K - ε ≤ witt_lift_binary_variable_weight P := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, h_lt_99⟩ : ∃ δ, 0 < δ ∧ Real.pi * δ = ε / 2 :=
    ⟨ε / 2 / Real.pi, by positivity, mul_div_cancel₀ _ Real.pi_ne_zero⟩
  have hη : 0 < δ / R ^ 2 := by positivity
  have h_loc_15790 : IsBounded {p | weighted_order_bound K p} := hK.isBounded.subset fun p hp => hp.1
  have key : ∀ θ, ∃ p ∈ {p | weighted_order_bound K p}, ultrametric_theta_torsion_criterion K θ ≤ block_angle_weight θ p + δ := fun θ => by
    have hc : Continuous fun q : double_block_equiv => block_angle_weight θ q + δ / R ^ 2 * ‖q‖ ^ 2 := by
      unfold block_angle_weight; fun_prop
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn eva_108 hc.continuousOn
    have hm := isMaxOn_iff.1 hmax
    refine ⟨p, exposed_of_quadratic_max hp hη hm, FiniteIntegration_1.torsion_bound_of_weight_bound eva_108 fun q hq => ?_⟩
    have h2 : ‖p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hRK p hp, norm_nonneg p]
    nlinarith [hm q hq, mul_nonneg hη.le (sq_nonneg ‖q‖), mul_le_mul_of_nonneg_left h2 hη.le,
      div_mul_cancel₀ δ (pow_pos hR 2).ne']
  have h_le_3214 := FiniteIntegration_1.support_integral_le_add_pi_mul hK.isBounded h_loc_15790 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := key θ
    rw [FiniteIntegration_1.block_angle_weight_zero, add_zero]
    linarith [FiniteIntegration_1.theta_value_le_uniform_bound h_loc_15790 hp θ]
  obtain ⟨S, h_loc_22759, h_arg_4186, hS⟩ := exists_finite_approximation h_loc_15790 (let ⟨p, hp, _⟩ := key 0; ⟨p, hp⟩)
    (half_pos hε)
  exact ⟨S, h_loc_22759, fun p hp => h_arg_4186 hp, by linarith⟩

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

private theorem eventually_mul_le_right (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have h : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 (c * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (eventually_le_nhds (by rwa [mul_zero]))

theorem exists_finite_fiber_approximation (K : B → Set double_block_equiv) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P r γ₀, FiniteFiberApproximation K ε P r γ₀ := by
  classical
  have hS : ∀ b, ∃ P : Finset double_block_equiv, ((K b).Subsingleton → P = ∅) ∧
      (¬(K b).Subsingleton → P.Nonempty ∧ witt_lift_binary_variable_weight (K b) - ε ≤ witt_lift_binary_variable_weight P) ∧
      ∀ p ∈ P, weighted_order_bound (K b) p ∧ (K b).Nontrivial := fun b => by
    by_cases h : (K b).Subsingleton
    · exact ⟨∅, fun _ => rfl, fun h' => (h' h).elim, by simp⟩
    · obtain ⟨P, eva_108, hs, hV⟩ := exists_finite_exposed_approximation (hK b).2 (hK b).1 hε
      exact ⟨P, fun h' => (h h').elim, fun _ => ⟨eva_108, hV⟩,
        fun p hp => ⟨hs p hp, Set.not_subsingleton_iff.1 h⟩⟩
  choose P h_arg_14505 h_arg_13674 hPs using hS
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p _ =>
      (eventually_all_finset _).2 fun q _ =>
        eventually_imp_distrib_left.2 fun hpq => eventually_mul_le_right 2 (dist_pos.2 hpq)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => by
      obtain ⟨q, hq, hqp⟩ := (hPs b p hp).2.exists_ne p
      exact (eventually_mul_le_right 1 (dist_pos.2 hqp)).mono fun r h =>
        ⟨q, hq, fun hb => by linarith [Metric.mem_ball.1 hb]⟩
  obtain ⟨r, ⟨happ, hout, eval2_smul_of_is_homogeneous⟩, hr0⟩ := ((h1.and (h2.and
    (eventually_mul_le_right ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hg : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b,
      2 * γ ≤ witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K b \ Metric.ball p r) :=
    eventually_all.2 fun b => (eventually_all_finset _).2 fun p hp => eventually_mul_le_right 2
      (sub_pos.2 ((hPs b p hp).1.integral_lt_of_remove_ball (hK b).2.isBounded hr0 (hout b p hp)))
  obtain ⟨γ₀, weight_difference_bound, hγ⟩ := (hg.and self_mem_nhdsWithin).exists
  exact ⟨P, r, γ₀, ⟨hr0, hγ, fun b p hp => (hPs b p hp).1.1, h_arg_14505, h_arg_13674, happ, hout, weight_difference_bound,
    by rw [← mul_assoc]; exact eval2_smul_of_is_homogeneous⟩⟩

theorem FiniteFiberApproximation.exists_finite_fiber_cover {K : B → Set double_block_equiv} {ε r γ₀ : ℝ} {P : B → Finset double_block_equiv}
    (h : FiniteFiberApproximation K ε P r γ₀) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset double_block_equiv)
    (hS : ∀ b, (S b : Set double_block_equiv) ⊆ K b) (b : B) :
    ∃ V : Finset double_block_equiv, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set double_block_equiv) ⊆ K b ∧ witt_lift_binary_variable_weight (K b) - γ₀ ≤ witt_lift_binary_variable_weight V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  choose o ho using h.out b
  obtain ⟨N, h_loc_1298, analytic_extension_condition_14, h_loc_19944⟩ := exists_finite_approximation (hK b).2.isBounded (hK b).1 h.gamma_pos_1
  refine ⟨N ∪ S b ∪ P b ∪ (P b).attach.image fun p => o p.1 p.2, h_loc_1298.mono fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => by simp [hx], ?_,
    h_loc_19944.trans (bounded_set_bound_mono (fun x hx => by simp [hx]) (Finset.finite_toSet _).isBounded),
    fun p hp => ⟨o p hp, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _
      ⟨p, hp⟩)), (ho p hp).2⟩⟩
  simp only [Finset.coe_union, Finset.coe_image]
  exact Set.union_subset (Set.union_subset (Set.union_subset analytic_extension_condition_14 (hS b)) (h.mem b))
    (Set.image_subset_iff.2 fun p _ => (ho p.1 p.2).1)

end Ari_102.FiniteConfigurations.ContinuousIntegral
