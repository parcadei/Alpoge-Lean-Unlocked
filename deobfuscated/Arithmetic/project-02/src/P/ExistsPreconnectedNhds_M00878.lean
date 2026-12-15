import P.DirectionalValuationData_M17190
import P.LocalPowerRoot_M30795
import P.CoveringFiberCardinality_M06550
import P.WeightedSequenceRelations_M47944

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open DifferentialIntegration.differential_continuity_condition_2.DifferentiableOn_1 DifferentialIntegration.differential_continuity_condition_2.ContinuousSequence DifferentialIntegration.differential_continuity_condition_2.PolynomialContinuity

private theorem BoundaryClosedFlags.exists_preconnected_nhds (hS : extend_family_off_zero_locus) {X : Type} [TopologicalSpace X] {n : ℕ} (U : BoundaryClosedFlags X n)
    (hU : U.radial_contraction_condition) (h_mem_2487 : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, h_loc_20222, exi_115, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : Hyperbolic_1.Space_1 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, computability_principle_3⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_loc_20222 (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => computability_principle_3 hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.exists_nearby_value_with_bounded_finset (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have h_cont_80 : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := h_cont_80.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have h_ne_zero_788 : U.evaluation_chart_condition (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ h_ne_zero_788.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := exi_115 _ _ h_ne_zero_788 (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (h_mem_2487.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (h_mem_2487.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' h_loc_21736 h2'
    exact ⟨U.p x', h2', h_loc_21736⟩

theorem differentiable_continuity_criterion : directional_differential_continuity_condition := by
  intro hL hC n d m X _ U y hU h_mem_2487 hy hm
  obtain ⟨commuting_matrix_polynomial_relation, hconn⟩ := hU
  set E := graded_cover_space (d + 2) m hm with h_loc_18443
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y commuting_matrix_polynomial_relation hy
  obtain ⟨hlo_107, h_arg_12818⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, h_arg_12818.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have h_mem_2513 : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := covering_fiber_cardinality (E.proj y) U.Ω E.deg h_mem_2487 hconn
    (fun x hx N hN => BoundaryClosedFlags.exists_preconnected_nhds hL.analytic_family_specialization_1 U commuting_matrix_polynomial_relation h_mem_2487 hx hN) h_arg_12818.1 h_arg_12818.2 z₀
    h_mem_2513
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with h_loc_13171
  set π : C → X := E.proj y ∘ Subtype.val with h_arg_5047
  have h_loc_17325 : Continuous π := hlo_107.comp continuous_subtype_val
  have h_loc_3699 : U.Isc_100 π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.DifferentiablePointGerm fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, h_loc_3699, h_loc_17325, ⟨(hL.cover n X C U π e commuting_matrix_polynomial_relation h_loc_3699).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr h_mem_2513)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have scaled_root_bound : ∀ w : C, (w.1.1.2 : OrderedRootData (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : OrderedRootData (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : OrderedRootData (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have eva_108 : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : OrderedRootData (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => scaled_root_bound w⟩
    · intro O σ hσ
      have hs : U.evaluation_chart_condition O (π ∘ σ) := ⟨hσ.1, h_loc_17325.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact local_power_root hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => scaled_root_bound (σ ξ)) (fun ξ _ => eva_108 _)
    · obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_16034, heq, -⟩ := hL.germ_control_of_bounded_norm n X U commuting_matrix_polynomial_relation
      have hneg : U.is_differentiable_function fun _ => -1 := by simpa using exists_mvpolynomial_of_bivariate (MvPolynomial.C (-1))
      have hg : U.is_differentiable_function fun x => y x i - y x j :=
        heq _ _ (h_loc_16034 _ _ (hy.2.2 i) (h_loc_16034 _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (exists_mvpolynomial_of_bivariate U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + exists_bounded_radical_certificate (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + exists_bounded_radical_certificate (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ exists_bounded_radical_certificate (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have h_loc_3705 : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have exc_101 : 0 ≤ t := norm_nonneg _
      have denominator_mul_height_le_prod : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have h_loc_8926 : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have h_lt_802 : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have h_le_3405 : 0 ≤ K' := by
            by_contra h_gt_3
            replace h_gt_3 := not_le.mp h_gt_3
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos h_gt_3 (by positivity)
            nlinarith [mul_nonneg h_lt_802.le exc_101]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt h_lt_802
            nlinarith [mul_le_mul_of_nonneg_left hQb h_le_3405]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) h_loc_3705))
      have hr : ‖(w.1.1.2 : OrderedRootData (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : OrderedRootData (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, scaled_root_bound w] at this
          linarith
      have h_loc_18451 : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have global_bound_of_local_estimates : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ exc_101 h_loc_8926 a
      calc t ^ a * ‖(w.1.1.2 : OrderedRootData (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add global_bound_of_local_estimates h_loc_18451
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
