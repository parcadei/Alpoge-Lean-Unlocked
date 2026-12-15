module

public import P.TwoPointTestFunction_M29647

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

structure BasedComparisonFamily (X P₀ : EquivariantVectorCovectorFamily a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → EquivariantVectorCovectorFamily a
  Q : ℝ → EquivariantVectorCovectorFamily a
  compatibility_eq : theta_transformation_law P₀ X
  base : ∀ t ∈ D, theta_transformation_law (E t) X
  pointwise_prime_bound : ∀ t ∈ D, theta_transformation_law (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, theta_transformation_law (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  ske_100 : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → has_line_deriv_at_pairing (E s) (E t) = has_line_deriv_at_pairing (E s) (E s)
  bot : ∀ t ∈ D, t < lo → has_line_deriv_at_pairing (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, ScalarRetractionFamily P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace BasedComparisonFamily
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : EquivariantVectorCovectorFamily a} {lo : ℝ} {D : Set ℝ} (R : BasedComparisonFamily X P₀ lo D)
theorem self_pairing_mono {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : has_line_deriv_at_pairing (R.E s) (R.E s) ≤ has_line_deriv_at_pairing (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).pairing_le_of_theta_law (R.compat s hs t ht) (theta_transformation_refl _)
  rwa [R.ske_100 s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem theta_law_of_transformation {t} (ht : t ∈ D) {W} (h₀ : theta_transformation_law P₀ W) (h : theta_transformation_law (R.E t) W) : theta_transformation_law (R.Q t) W :=
  (R.sum t ht).local_sections_of_radial_contraction h₀ (theta_transformation_smul_left h _)

theorem exists_differentiable_local_inverse {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, TwoPointTestFunction (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, theta_transformation_law (R.E (u k)) W) → theta_transformation_law Y W := by
  let G : ℕ → ℝ := fun k => has_line_deriv_at_pairing (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.self_pairing_mono (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact self_pairing_nonneg _⟩
  have h_loc_17199 : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [sq_distance_eq_pairing_expansion, R.ske_100 _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_ultralimit_functional _ (fun m k => R.compat _ (hD m) _ (hD k)) h_loc_17199
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem exists_universal_witt_pair (hD : Dense D) : ∃ R' : BasedComparisonFamily X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => has_line_deriv_at_pairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu h_loc_23061 hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE hlo_107 using fun t => R.exists_differentiable_local_inverse (hu t).antitone fun k => (h_loc_23061 t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (h_loc_23061 t k).2
  have invariant_form_period : ∀ t k, t < u t k := fun t k => (h_loc_23061 t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have continuous_dbar_norm_sq_sum : ∀ t, ∀ d ∈ D, theta_transformation_law (E t) (R.E d) := fun t d hd => hlo_107 t _ fun k => R.compat _ (uD t k) d hd
  have block_matrix_complexity_bound : ∀ s t, theta_transformation_law (E s) (E t) := fun s t => hlo_107 s _ fun k => (continuous_dbar_norm_sq_sum t _ (uD s k)).symm
  have c₀ : ∀ t, theta_transformation_law (E t) P₀ := fun t => hlo_107 t _ fun k => R.pointwise_prime_bound _ (uD t k)
  have eventually_one_le_weighted_norm_sq : ∀ t m k, theta_transformation_law (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    limit_preserves_order ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (eventually_one_le_weighted_norm_sq t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => theta_transformation_refl _) (hE t) (filtration_map_preserves_constants _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    limit_preserves_order (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (invariant_form_period t k).le)) (fun _ _ => theta_transformation_refl _)
      (fun _ k => R.compat d hd _ (uD t k)) (eventually_one_le_weighted_norm_sq t) (filtration_map_preserves_constants _) (hE t)
  have h_lt_705 : ∀ t, ∀ d ∈ D, t < d → has_line_deriv_at_pairing (E t) (R.E d) = has_line_deriv_at_pairing (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).has_line_deriv_at_pairing _) ((hE t).tendsto_self_pairing.congr'
      ((ev h).mono fun k hk => (R.ske_100 _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → has_line_deriv_at_pairing (E t) (E t) ≤ has_line_deriv_at_pairing (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).tendsto_self_pairing ((ev h).mono fun k hk => R.self_pairing_mono (uD t k) hd hk.le)
  have hs : ∀ t, theta_transformation_law P₀ (((p : ℝ≥0) - 1) • E t) := fun t => theta_transformation_smul (c₀ t).symm _
  have hQ : ∀ t, TwoPointTestFunction (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    two_point_test_of_pair (fun k => R.sum _ (uD t k)) (box_scalar_retraction _) (filtration_map_preserves_constants _) (projective_generator_scaling tendsto_const_nhds (hE t))
  have h_loc_14634 : ∀ t k, theta_transformation_law (R.Q (u t k)) X := fun t k => R.theta_law_of_transformation (uD t k) R.compatibility_eq (R.base _ (uD t k))
  have h_loc_23230 : ∀ t m k, theta_transformation_law (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.theta_law_of_transformation (uD t m) (R.theta_law_of_transformation (uD t k) (theta_transformation_refl _) (R.pointwise_prime_bound _ (uD t k))).symm
      (R.theta_law_of_transformation (uD t k) (R.pointwise_prime_bound _ (uD t m)).symm (eventually_one_le_weighted_norm_sq t k m)).symm
  let R' : BasedComparisonFamily X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      compatibility_eq := R.compatibility_eq
      base := fun t _ => hlo_107 t _ fun k => R.base _ (uD t k)
      pointwise_prime_bound := fun t _ => c₀ t
      compat := fun s _ t _ => block_matrix_complexity_bound s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.exists_root_reflection_matrix _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (block_matrix_complexity_bound s t)
      ske_100 := fun s _ t _ h => by
        have := (hE t).has_line_deriv_at_pairing (E s)
        simp only [pairing_comm_1 _ (E s), h_lt_705 s _ (uD t _) (h.trans_lt (invariant_form_period t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (self_pairing_nonneg _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (invariant_form_period t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => box_scalar_retraction _
      lower := fun t _ =>
        limit_preserves_order (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (theta_transformation_refl X).smul _ _)
          (fun _ k => theta_transformation_smul_left (h_loc_14634 t k).symm _) (h_loc_23230 t)
          (projective_generator_scaling ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (filtration_map_preserves_constants X)) (hQ t)
      upper := fun t _ h =>
        limit_preserves_order (.of_forall fun k => R.upper _ (uD t k) (h.trans (invariant_form_period t k).le)) (h_loc_23230 t)
          (fun m _ => theta_transformation_smul (h_loc_14634 t m) _) (fun _ _ => (theta_transformation_refl X).smul _ _) (hQ t)
          (projective_generator_scaling ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (filtration_map_preserves_constants X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.self_pairing_mono trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).tendsto_self_pairing.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (invariant_form_period t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end BasedComparisonFamily

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
