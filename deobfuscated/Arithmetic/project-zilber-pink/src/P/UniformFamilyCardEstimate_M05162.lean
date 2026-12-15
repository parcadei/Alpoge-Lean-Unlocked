module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PolynomialSumBound_M52273
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.FinsetSumMemCone_M52545
public import P.ScaledDistanceComparison_M31661
public import P.EqZeroOfDerivationRelation_M87397

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem disjoint_local_family_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, characteristic_locus → Γ j} {I : ι → Finset prime_measure_index} (h_linIndep_45 : ∀ j, DependsOn (Z j) (I j : Set prime_measure_index))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    witt_lift_matrix_condition W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => witt_lift_matrix_condition W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← valuation_matrix_const (W := W) ()]
    exact valuation_matrix_eq_of_same_fibers (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set prime_measure_index) := by
      intro x y hxy
      funext j
      exact h_linIndep_45 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (independent_sum_and_orthogonality (W := W) (indep_of_disjoint_supports (h_linIndep_45 a) hdl hdis)).1]
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' e
      simp only [exi_114, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem loc_pi {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem dist_smul_embedding (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel)
    (t : ℝ≥0) : dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • w.W.F x)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.exists_alg_closed_valuation_extension p).filtration_projection_properties (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.exists_alg_closed_valuation_extension p).filtration_projection_properties (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have h_lt_269 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.eval_weighted_homogeneous_scale t).EventualResidueModel := ⟨K, hK.eval_weighted_homogeneous_scale h_lt_269⟩
    have hxs' : (x'.eval_weighted_homogeneous_scale t).EventualResidueModel := ⟨K', hK'.eval_weighted_homogeneous_scale h_lt_269⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have h_loc_25231 := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← h_loc_25231, w.toMaskedCoefficientBounds.dist_eq_coordinate_dist p hxs hxs', normalize_eq_self_of_zero (w.W.eventual_residue_invariants hxs).1,
      normalize_eq_self_of_zero (w.W.eventual_residue_invariants hxs').1, hsx, h_loc_25231, MetricCone.dist_smul_smul]

private theorem disjoint_coordinates_independent (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {n : (w.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X}
    (hn : (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → characteristic_locus → Γ} {I : Fin N → Finset prime_measure_index}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (h_linIndep_45 : ∀ j, DependsOn (Z j) (I j : Set prime_measure_index))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (Z j)) n).sum ≤
      (w.exists_alg_closed_valuation_extension p).b ((l.map fun j => witt_lift_matrix_condition w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [Place_1.eq_zero_of_derivation_relation]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : witt_lift_matrix_condition w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => witt_lift_matrix_condition w.W (Z j)).foldr (· ⊞₂ ·) 0 := disjoint_local_family_bound w.W h_linIndep_45 hd l hl'.2
    have h_le_3234 : Loc (Z a) := ⟨I a, h_linIndep_45 a⟩
    have h_le_352 : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => h_linIndep_45 j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := pair_weight_le_of_density_zero (w.exists_alg_closed_valuation_extension p) (w.W.eventual_residue_invariants (eventual_residue_model_of_local h_le_3234)).1 (w.W.eventual_residue_invariants (eventual_residue_model_of_local h_le_352)).1
      (dist_smul_embedding w p (eventual_residue_model_of_local h_le_3234) (eventual_residue_model_of_local h_le_352)) hn
    have hb' : (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (Z a)) n + (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (Z a) ⊞₂ witt_lift_matrix_condition w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have h_loc_17198 := ih hl'.2
    rw [← ht] at h_loc_17198
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem uniform_family_card_estimate (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) (n : (w.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) (hn : (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → characteristic_locus → Γ) (hY : siegel_uniformization_1 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n ProjectiveKobayashiChain.o +
      10 ^ 6 * w.extension_set_of_finset * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_loc_3583, h_loc_10636⟩ := joint_iff_marginals_and_independence.mp hY
  have h_loc_20694 : ∀ j, Loc (Y j) := fun j => (h_loc_3583 j).1
  have h_le_7039 : Loc (fun ω j => Y j ω) := loc_pi h_loc_20694
  have h_loc_19150 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have height_bound_scaled_monomial : prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun j => witt_lift_matrix_condition w.W (Y j)) = witt_lift_matrix_condition w.W (fun ω j => Y j ω) := by
    rw [← first_iterate_eq_joint_value w.W h_loc_10636 h_loc_20694]
    unfold exists_iterate_close_to_constant
    simp
  obtain ⟨g, I, hd, h_linIndep_45⟩ := h_loc_10636.exists_reindex_disjoint_dependencies
  set n' := (w.exists_universal_polynomial_system p).ordered_iso_apply_mem g n
  have hn' : (w.exists_alg_closed_valuation_extension p).compact_chart_density_gluing n' = 0 := by
    rw [← hn]
    exact (w.exists_universal_polynomial_system p).compact_chart_density_gluing g n.pt.2
  have hlist := disjoint_coordinates_independent w p hn' hd h_linIndep_45 (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex g (Y j))) n' = (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (Y j)) n := fun j => by
    rw [← smul_local_observable g (h_loc_20694 j), NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact w.toMaskedCoefficientBounds.pairing_action_invariant p g _ n
  have e2 : g • prime_power_fiber_scaling_finset_sum Finset.univ (fun j => witt_lift_matrix_condition w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [smul_finset_sum_character_1]
    unfold prime_power_fiber_scaling_finset_sum
    congr 1
    apply List.map_congr_left
    intro j _
    exact smul_local_observable g (h_loc_20694 j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, NormalizedMeasureAction.smul_eq_left_mul_matrix, w.toMaskedCoefficientBounds.pairing_action_invariant p g _ n, height_bound_scaled_monomial] at hlist
  have h0 : (witt_lift_matrix_condition w.W (fun ω j => Y j ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.W.eventual_residue_invariants (eventual_residue_model_of_local h_le_7039)).1
  have hnb : isi_100 (witt_lift_matrix_condition w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := local_value_sq_eq (W := w.W) hY.1
    rw [h_loc_19150] at h2
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n ProjectiveKobayashiChain.o := dist_nonneg
  have hbv : (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n ProjectiveKobayashiChain.o := by
    calc (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (fun ω j => Y j ω)) n ≤ |(w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ isi_100 (witt_lift_matrix_condition w.W (fun ω j => Y j ω)).exists_maximal_ideal_of_valuation * dist n ProjectiveKobayashiChain.o := (w.exists_alg_closed_valuation_extension p).abs_coordinate_le_mul_dist _ n
      _ = isi_100 (witt_lift_matrix_condition w.W (fun ω j => Y j ω)) * dist n ProjectiveKobayashiChain.o := by rw [normalize_eq_self_of_zero h0]
      _ ≤ √(N * T) * dist n ProjectiveKobayashiChain.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have extension_size_le : 0 ≤ w.extension_set_of_finset := le_trans (by positivity) w.card_domain_le_bound
  have h_lt_1115 : 0 < ε ^ 2 := by positivity
  have exh_100 : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_1115]
    nlinarith
  have h_le_1417 : 0 ≤ 10 ^ 6 * w.extension_set_of_finset * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) extension_size_le) (by positivity))
      (by linarith)) hε.le) exh_100
  have hε0 : 0 ≤ 10 * N * ε * dist n ProjectiveKobayashiChain.o := by positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (√(N * T) + 10 * N * ε) * dist n ProjectiveKobayashiChain.o = √(N * T) * dist n ProjectiveKobayashiChain.o + 10 * N * ε * dist n ProjectiveKobayashiChain.o := by
    ring
  linarith

end com_125.Field.Quantitative_1
