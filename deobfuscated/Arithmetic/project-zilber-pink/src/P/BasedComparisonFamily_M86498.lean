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

theorem self_pairing_mono {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    has_line_deriv_at_pairing (R.E s) (R.E s) ≤ has_line_deriv_at_pairing (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have h_loc_11380 : theta_transformation_law W (R.E t) := hW.theta_law_of_scalar_retraction_1 hc (theta_transformation_refl _)
  linarith [hW.has_line_deriv_at_pairing hc h_loc_11380, h_loc_11380.line_derivative_pairing_nonnegative, R.ske_100 s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem theta_law_of_transformation {t} (ht : t ∈ D) {W} (h₀ : theta_transformation_law P₀ W) (h : theta_transformation_law (R.E t) W) :
    theta_transformation_law (R.Q t) W :=
  (R.sum t ht).local_sections_of_radial_contraction h₀ (theta_transformation_smul_left h _)
theorem exists_differentiable_local_inverse {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, TwoPointTestFunction (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, theta_transformation_law (R.E (u k)) W) → theta_transformation_law Y W := by
  have hu : CauchySeq fun k => has_line_deriv_at_pairing (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.self_pairing_mono (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact self_pairing_nonneg _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (has_line_deriv_at_pairing (R.E (u m)) (R.E (u m))) (has_line_deriv_at_pairing (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [sq_distance_eq_pairing_expansion, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.ske_100 _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [pairing_comm_1 (R.E (u m)) (R.E (u n)), R.ske_100 _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_ultralimit_functional _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem exists_universal_witt_pair (hD : Dense D) : ∃ R' : BasedComparisonFamily X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => has_line_deriv_at_pairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ h_loc_10266 h_loc_20095 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' hle_121 hc using fun t => R.exists_differentiable_local_inverse (hσ t).antitone fun k => (h_loc_10266 t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (h_loc_20095 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → has_line_deriv_at_pairing (E' t) (E' t) ≤ has_line_deriv_at_pairing (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (hle_121 t).tendsto_self_pairing ((ev t s h).mono fun k hk => R.self_pairing_mono (h_loc_10266 t k).2 hs hk.le)
  have hmono : Monotone fun t => has_line_deriv_at_pairing (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (hle_121 t').tendsto_self_pairing (Eventually.of_forall fun k =>
      hK t _ (h_loc_10266 t' k).2 (h.trans_lt (h_loc_10266 t' k).1))
  have block_matrix_complexity_bound : ∀ t W, (∀ s ∈ D, theta_transformation_law (R.E s) W) → theta_transformation_law (E' t) W := fun t W h =>
    hc t W fun k => h _ (h_loc_10266 t k).2
  have continuous_dbar_norm_sq_sum : ∀ t t' m n, theta_transformation_law (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (h_loc_10266 t m).2 _ (h_loc_10266 t' n).2
  have matrix_family_bilinear_form : ∀ s t, s < t → has_line_deriv_at_pairing (E' s) (E' t) = has_line_deriv_at_pairing (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → has_line_deriv_at_pairing (E' t) (R.E r) = has_line_deriv_at_pairing (R.E r) (R.E r) := fun r hr exists_log_height_bound_of_monic =>
      tendsto_nhds_unique ((hle_121 t).has_line_deriv_at_pairing _) (tendsto_const_nhds.congr fun k =>
        (R.ske_100 r hr _ (h_loc_10266 t k).2 (exists_log_height_bound_of_monic.trans (h_loc_10266 t k).1).le).symm.trans (pairing_comm_1 _ _))
    exact tendsto_nhds_unique ((hle_121 s).has_line_deriv_at_pairing (E' t)) ((hle_121 s).tendsto_self_pairing.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (h_loc_10266 s k).2 hk).symm.trans (pairing_comm_1 _ _)))
  have h_loc_14634 : ∀ s ∈ D, theta_transformation_law (R.Q s) X := fun s hs => R.theta_law_of_transformation hs R.compatibility_eq (R.base s hs)
  have h_loc_23230 : ∀ t m n, theta_transformation_law (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.theta_law_of_transformation (h_loc_10266 t m).2 (R.theta_law_of_transformation (h_loc_10266 t n).2 (theta_transformation_refl P₀) (R.pointwise_prime_bound _ (h_loc_10266 t n).2)).symm
      (R.theta_law_of_transformation (h_loc_10266 t n).2 (R.pointwise_prime_bound _ (h_loc_10266 t m).2).symm (continuous_dbar_norm_sq_sum t t n m)).symm
  have coordinate_field_const : ∀ t, theta_transformation_law P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    theta_transformation_smul (block_matrix_complexity_bound t P₀ R.pointwise_prime_bound).symm _
  have hQ : ∀ t, TwoPointTestFunction (fun k => R.Q (σ t k)) (P₀.box _ (coordinate_field_const t)) := fun t =>
    two_point_test_of_pair (fun k => R.sum _ (h_loc_10266 t k).2) (box_scalar_retraction _) (filtration_map_preserves_constants P₀)
      (projective_generator_scaling tendsto_const_nhds (hle_121 t))
  refine ⟨⟨E', fun t => P₀.box _ (coordinate_field_const t), R.compatibility_eq, fun t _ => block_matrix_complexity_bound t X R.base,
    fun t _ => block_matrix_complexity_bound t P₀ R.pointwise_prime_bound, fun s _ t _ => block_matrix_complexity_bound s _ fun r hr =>
      (block_matrix_complexity_bound t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (matrix_family_bilinear_form s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => box_scalar_retraction _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.exists_root_reflection_matrix _
    exact limit_preserves_order ((ev s t h).mono fun k hk =>
      R.mono _ (h_loc_10266 s k).2 _ (h_loc_10266 t k).2 (hk.trans (h_loc_10266 t k).1).le)
      (continuous_dbar_norm_sq_sum s s) (continuous_dbar_norm_sq_sum s t) (continuous_dbar_norm_sq_sum t t) (hle_121 s) (hle_121 t)
  · exact tendsto_nhds_unique (hle_121 t).tendsto_self_pairing (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (h_loc_10266 t k).2 hk).symm))
  · have e := fun k => R.top _ (h_loc_10266 t k).2 (h.trans (h_loc_10266 t k).1.le)
    exact ⟨tendsto_nhds_unique (hle_121 t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (hle_121 t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact limit_preserves_order (Eventually.of_forall fun k => R.lower _ (h_loc_10266 t k).2)
      (fun _ _ => (theta_transformation_refl X).smul _ _)
      (fun _ n => theta_transformation_smul_left (h_loc_14634 _ (h_loc_10266 t n).2).symm _) (h_loc_23230 t)
      (projective_generator_scaling ((continuous_real_toNNReal.tendsto _).comp ((h_loc_20095 t).min tendsto_const_nhds))
        (filtration_map_preserves_constants X)) (hQ t)
  · exact limit_preserves_order (Eventually.of_forall fun k => R.upper _ (h_loc_10266 t k).2 (h.trans (h_loc_10266 t k).1.le))
      (h_loc_23230 t) (fun m _ => theta_transformation_smul (h_loc_14634 _ (h_loc_10266 t m).2) _)
      (fun _ _ => (theta_transformation_refl X).smul _ _) (hQ t)
      (projective_generator_scaling ((continuous_real_toNNReal.tendsto _).comp ((h_loc_20095 t).const_mul _)) (filtration_map_preserves_constants X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((hle_121 t).tendsto_self_pairing.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (h_loc_10266 t k).1)] with t' ht'
  exact (hK t' _ (h_loc_10266 t k).2 ht').trans_lt hk
end BasedComparisonFamily

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
