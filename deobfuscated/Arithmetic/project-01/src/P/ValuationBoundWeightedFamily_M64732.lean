import P.IntegralValuationPresentation_M93984
import P.EvalWeightedHomogeneousScale_M85943

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces_1
namespace ProjectiveVarieties_1.B

theorem card_common_zeros_le_of_not_dvd.valuation_bound_weighted_family {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → is_polynomial_map N A) (φ) :
    coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) φ = f (coefficient_eval G φ) :=
  RingHom.congr_fun (f := coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G)) (g := f.comp (coefficient_eval G)) (ringHom_ext (fun r => by simp) fun u => by
    simp [coefficient_eval, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]) φ

theorem atlas_finite_coordinates : ArithmeticAtlasHypotheses → homogeneous_test_iterate_bound := by
  intro o N n d u u' J _ e
  have matrix_transform_bound_mono_1 := o.finset_of_reduction
  have sl := o.polynomial_property_of_reduction
  have co := o.subset_chains
  obtain ⟨B₂, e₂, exi_122, ha⟩ := e.arch
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν G G' P st
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, vector_submodule_of_matrix, hs⟩ := matrix_transform_bound_mono_1 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ maximal_valuation_difference family_projection_1 hc => ?_⟩
  have local_pair_relation : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ local_pair_relation fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear local_pair_relation
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have aev_100 := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A J J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ st.base
  have map_ring_bifiltration_exp_mul_exp := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have embed_doubled_index : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), valuation_le_aeval_pow ϑ (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) w v =
      coordinate_condition_iterate ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => map_ring_bifiltration_exp_mul_exp p δ (v i) w (v i) fun x => aev_100 x _)
  have cf : ∀ (v : Fin p → ℂ) j α, (differentiable_on_fderiv_apply δ G (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i ((G j).coeff α)) :=
    fun v j α => by simp [differentiable_on_fderiv_apply, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_sum, coeff_map, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_loc_9012 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 family_projection_1).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun _ => 1) f1 (fun i j => analyticOnNhd_const)
    (fun y _ => ⟨by simp, fun x => by rw [Matrix.one_mulVec]⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (coefficient_eval G (e.φ t))‖ / (B₂ * R ^ e₂)) maximal_valuation_difference (by positivity) (fun b α => ⟨by
      rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]
      exact (hc _ _).1, fun i => by
      refine (congrArg (fun G : J → GeneratedDegreeBound N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => aev_100 x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_loc_9012]
      exact (inv_mul_le_one₀ family_projection_1).2 ((hc _ _).2 i)⟩) fun x hx x1 => by
      obtain ⟨ι, κ, h⟩ := ha t (eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G) R (fun j => (st.base.1 j).map _) maximal_valuation_difference
        (fun j α => by rw [eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]; exact (hc j α).1) x hx x1
      rw [card_common_zeros_le_of_not_dvd.valuation_bound_weighted_family] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [embed_doubled_index, embed_doubled_index, h_arg_1201.eval_weighted_homogeneous_scale, h_loc_9012] at h
  refine (NumberFieldValuationRings.matrix_relation_of_modular_compatibility p0 family_projection_1 h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties_1.B
