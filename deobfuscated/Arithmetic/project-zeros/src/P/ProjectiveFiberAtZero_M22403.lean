module
public import P.PolynomialTransformDegreeBound_M51897
public import P.SubmoduleMapSmul_M08807
public import P.ConfigurationMapNormalization_M12124
public import P.ShiftedStepApply_M38925

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible.HeightOneIntegrability
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ring_lift_compatible

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {F G : K[X]} {𝔟 : SaturatedSiegelFamilyData M}

theorem prime_weight_step_eq (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.prime_weight_bound_of_uniform_estimate A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem projective_det_ne_zero : (projective_point_matrix ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : projective_point_matrix ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem projective_fiber_at_zero (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G)
    (hψ : rational_map_apply F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) := by
  have hne_106 : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : polynomial_pair_index F 0 = 0 := by simp [polynomial_pair_index, natDegree_eq_zero_of_isUnit hu]
    omega
  have scaled_root_bound : G.eval 0 = 0 := by
    have h := hψ
    change tangent_minor_cross_identity (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold tangent_minor_cross_identity at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨hne_106, scaled_root_bound⟩

def model_level_weight (𝔟 : SaturatedSiegelFamilyData M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.estimate_of_single_depth_weight (projective_point_matrix ((0 : K) : OnePoint K)) ((scale_element z φ).prime_weight_bound_of_uniform_estimate (n : ℝ≥0))

theorem monotone_integral_weight (𝔟 : SaturatedSiegelFamilyData M) (z : M.F) (n : ℕ) : Monotone (model_level_weight 𝔟 z n) := by
  intro φ φ' hφ
  refine SaturatedSiegelFamilyData.depth_weight_mono 𝔟 projective_det_ne_zero fun a => step_mono_of_uniform_estimate (fun b => ?_) _ a
  rw [shifted_step_apply, shifted_step_apply]
  exact z.anti (by linarith)

theorem projective_combination_at_zero (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle)
    (hψ : rational_map_apply F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, model_level_weight 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      model_level_weight (transform_model_data F G (polynomial_pair_index F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (projective_det_ne_zero : (projective_point_matrix ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := PolynomialIndexBounds.projective_combination_at_zero_1 (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (scale_element z ((((r : ℕ) : ℝ) + θ) / e)).prime_weight_bound_of_uniform_estimate (n : ℝ≥0))
    ((scale_element ((e : ℝ≥0) • z) θ).prime_weight_bound_of_uniform_estimate ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have h_lt_250 : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((scale_element z ((((r : ℕ) : ℝ) + θ) / e)).prime_weight_bound_of_uniform_estimate (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [prime_weight_step_eq (n : ℝ≥0) (scale_element z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), shifted_step_apply]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((scale_element ((e : ℝ≥0) • z) θ).prime_weight_bound_of_uniform_estimate ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [prime_weight_step_eq ((e * n : ℕ) : ℝ≥0) (scale_element ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), shifted_step_apply]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, Mri_100.smul_step_bounds he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold model_level_weight
  rw [SaturatedSiegelFamilyData.depth_weight_eq_matrix_action_weight _ hg (scaled_truncation_bounded _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => SaturatedSiegelFamilyData.depth_weight_eq_matrix_action_weight 𝔟 hg (scaled_truncation_bounded z _ n)]
  simp only [SaturatedSiegelFamilyData.matrix_action_weight]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    transform_model_rank hFG hδ h_loc_701]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.exi_111) = ((e * n : ℕ) : ℝ) * 𝔟.exi_111 := by push_cast; ring
  linarith

theorem integral_unit_interval_subdivision {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem projective_combination_order_at_zero (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (h_loc_701 : 𝔟.polynomial_measure_principle)
    (hψ : rational_map_apply F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.estimate_of_single_depth_weight (projective_point_matrix (rational_map_apply F G ((0 : K) : OnePoint K))) z ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).estimate_of_single_depth_weight (projective_point_matrix ((0 : K) : OnePoint K)) ((finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := projective_fiber_at_zero hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G)
      (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (projective_det_ne_zero : (projective_point_matrix ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.estimate_of_single_depth_weight (projective_point_matrix ((0 : K) : OnePoint K)) (z.prime_weight_bound_of_uniform_estimate (n : ℝ≥0)) ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).estimate_of_single_depth_weight (projective_point_matrix ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).prime_weight_bound_of_uniform_estimate ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [SaturatedSiegelFamilyData.scaled_weight_estimate 𝔟 hg z n, SaturatedSiegelFamilyData.scaled_weight_estimate _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => model_level_weight 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply monotone_integral_weight
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, model_level_weight 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, model_level_weight (transform_model_data F G (polynomial_pair_index F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [integral_unit_interval_subdivision (monotone_integral_weight 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (monotone_integral_weight _ _ _).intervalIntegrable fun θ _ => ?_
    exact projective_combination_at_zero hFG hδ h_loc_701 hψ he he1 z n θ
  have h_ne_77 := (SaturatedSiegelFamilyData.tendsto_truncated_weight 𝔟 hg z).const_mul (e : ℝ)
  have h_loc_15268 := (SaturatedSiegelFamilyData.tendsto_truncated_weight (transform_model_data F G (polynomial_pair_index F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' h_ne_77 h_loc_15268 hint

end ExtendedRiemannHypothesis_1.ring_lift_compatible.HeightOneIntegrability
