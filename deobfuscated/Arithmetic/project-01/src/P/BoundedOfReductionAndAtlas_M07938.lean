import P.ReductionAndAtlasHypotheses_M18148
import P.ScaledDetEqOfMemSpan_M15953
import P.CommonZeroIffOfSpanEq_M55107
import P.ExistsExponentialCountingParameters_M54736
import P.AnalyticAtDet_M27597
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties_1
open ValuativeAnalysis MeasurableRestrictions

theorem bounded_of_reduction_and_atlas : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → separated_basis_arithmetic_scheme_condition → presentation_parameter_condition → intermediate_valuation_condition_5 → Bounded_1 := by
  intro _ matrix_transform_bound_mono_1 sl co h_cont_50 cont_diff_at_smul_fderiv_apply k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, vector_submodule_of_matrix, hs⟩ := matrix_transform_bound_mono_1 k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := cont_diff_at_smul_fderiv_apply p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ h_ne_zero_33 hA aev_100 S ⟨B', c', hsup⟩ ⟨M, hM⟩ transcendence_basis_specialization_step
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, projection_relations_vanish⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have maximal_valuation_difference : 1 ≤ R := projection_relations_vanish ▸ le_add_of_nonneg_right (norm_nonneg _)
  have derivation_place_bound_1 : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => projection_relations_vanish ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R maximal_valuation_difference derivation_place_bound_1
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h h_ne_zero_33 hA
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, r2⟩ := inv_product_pos_and_le_inv_mul_pow (B₀ := B₀) c₁ c vector_submodule_of_matrix maximal_valuation_difference
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have h_loc_13579 : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, polynomial_eval_at_point⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have le_valuation_subring_of_mem : IsOpen V := polynomial_eval_at_point ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [polynomial_eval_at_point] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, h_loc_13579 w ▸ a.2⟩
  have m₀ : w₀ ∈ V := polynomial_eval_at_point ▸ ⟨Metric.mem_ball_self tendsto_inv_pow_at_top_zero, (h_loc_13579 w₀).symm ▸ d0⟩
  have sV : evaluation_chart_condition (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨le_valuation_subring_of_mem, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have h_loc_15386 : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => projection_relations_vanish ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨commuting_span_involution_bound, e'⟩ := analytic_family_specialization_1 (p := p) co S le_valuation_subring_of_mem sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), valuation_le_aeval_pow ϑ (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G')
      (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) w v = coordinate_condition_iterate ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => aev_100 V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖coordinate_condition_iterate ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w₀ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ tendsto_inv_pow_at_top_zero r2 ((h_loc_13579 w₀).symm ▸ d0) fun w a b => by
      have monodromy_sup : w ∈ V := polynomial_eval_at_point ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (ValuativeAnalysis.eval_ne_zero_iff_eventually co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, matrix_reduction_of_auxiliary_bounds, -, integral_of_derivation_valuation_bounds⟩ := S.iter.integral_of_derivation_valuation_bounds p _ _ _ _ commuting_span_involution_bound w monodromy_sup
        obtain ⟨η, h_loc_2224, eη⟩ := integral_of_derivation_valuation_bounds 0 ![]
        refine ((common_zero_iff_of_span_eq matrix_reduction_of_auxiliary_bounds h_loc_2224.continuousAt).pow 2).congr ?_
        filter_upwards [eη, le_valuation_subring_of_mem.mem_nhds monodromy_sup] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w monodromy_sup, exists_equivariant_coordinate_algebra (f := fun w => ν (eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ))) (polynomial_eval_at_point ▸ h_cont_50 p w₀ _ _)
          (S.iter.const p _ _ _ _ commuting_span_involution_bound) m₀ monodromy_sup]
        refine S.iter.sup p _ _ _ _ commuting_span_involution_bound w monodromy_sup _ fun x homogeneous_relation_matrix β h0 t ht => ?_
        have o := (affine_ratio_cover_compatibility G' _ x).2 homogeneous_relation_matrix
        have h_loc_23187 : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [base_change_eval] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w monodromy_sup).2 x o β h_loc_23187 t fun i =>
          ⟨fun a => (mem_tangent_base_change_iff (((S.patch.homogeneous_system_of_integral_extension ℂ _ x o).2 β h_loc_23187).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, eval_map] using q
      · have spe_100 : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (le_valuation_subring_of_mem.mem_nhds (by simpa using monodromy_sup))
        refine MeasurableRestrictions.ana_100 (S.iter.first p _ _ _ _ commuting_span_involution_bound w monodromy_sup (e w monodromy_sup _ _ ▸ ValuativeAnalysis.eval_ne_zero_iff_eventually co S δ (Φ w)) z)
          (spe_100.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w monodromy_sup, e w monodromy_sup, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (transcendence_basis_specialization_step (Φ w) (2 * R) z (by linarith) (lo w monodromy_sup).2) 2
  rw [← polynomial_eval_at_point, h_loc_15386] at h1
  refine exists_exponential_counting_parameters (sq_nonneg _) (by positivity) maximal_valuation_difference h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ commuting_span_involution_bound ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, le_one_sub_inv_mul.mono fun _ b => (affine_ratio_cover_compatibility G' _ _).2 b, iterate_two_pow_le_ack⟩
    have t := lintegral_tsum_section_integrals D (fun i z => ‖(P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ z.1 : A →+* ℂ)).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((ProjectiveVarieties_1.centralizes_rational_vector.analytic_ring_condition σ J J' p _ _ _ _ commuting_span_involution_bound z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' le_valuation_subring_of_mem.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [gram_form_pushout]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (derivation_place_bound_1 l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) maximal_valuation_difference]

end ProjectiveVarieties_1
