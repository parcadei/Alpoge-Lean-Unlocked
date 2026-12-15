module

public import P.SqrtLePrimeMeasureBound_M14040
public import P.ObservableRelationPrimePowerZeroOne_M72875

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (entropy_le_of_observable polar_cone_of_indep adjoint_commutator_estimate disagreement_log_bound isc_100 prime_power_shift_estimate)
export _root_.Ari_102.PrimeLocalAnalysis (polar_comparison_of_indep frame_matrix_reindex_eq)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasure_3 (observable_trace_bound observable_relation_prime_power_zero_one observable_relation_pair_1 coordinate_pair_relation measure_le_add_of_cover measure_ne_comm)
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasure_3 (frame_weight_nonneg)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ Θ : Type}

theorem dist_add_right_le (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using dist_translate_scaled_sum x y x y'
theorem uniform_pair_bounded_comparison (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_translate_scaled_sum x y x' y
theorem uniformization_weighted_bound (x y : W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  simpa [isi_100] using dist_translate_scaled_sum x y 0 0
theorem fixed_points_subgroup_nonempty_closed_convex (Z : characteristic_locus → Γ) : Had_100.NonemptyClosedConvexSet {y : W.M.F | bou_100 Z y} :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2
theorem dist_filtration_map_le_1 (Z : characteristic_locus → Γ) (u u' : W.M.F) : dist (filtration_level_condition_bounded_filtration_map Z u) (filtration_level_condition_bounded_filtration_map Z u') ≤ dist u u' := by
  simpa [filtration_level_condition_bounded_filtration_map] using (Had_100.lipschitz_with_proj (fixed_points_subgroup_nonempty_closed_convex (W := W) Z)).dist_le_mul u u'
theorem bounded_filtration_map_mem (Z : characteristic_locus → Γ) (u : W.M.F) : bou_100 Z (filtration_level_condition_bounded_filtration_map Z u) := Had_100.proj_mem (fixed_points_subgroup_nonempty_closed_convex Z) u
theorem bounded_map_eq {Z : characteristic_locus → Γ} {u : W.M.F} (h : bou_100 Z u) : filtration_level_condition_bounded_filtration_map Z u = u :=
  Had_100.pro_108 (fixed_points_subgroup_nonempty_closed_convex Z) h
theorem dist_filtration_map_le_norm (Z : characteristic_locus → Γ) (u : W.M.F) : dist u (filtration_level_condition_bounded_filtration_map Z u) ≤ isi_100 u :=
  Had_100.dist_proj_le (fixed_points_subgroup_nonempty_closed_convex Z) u (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
theorem projector_value_le_add_dist (u u' : W.M.F) : isi_100 (exi_148 u) ≤ isi_100 (exi_148 u') + dist u u' := by
  have exists_eval_growth_lipschitz : dist (exi_148 u) (exi_148 u') ≤ dist u u' := by
    simpa [exi_148] using
      (Had_100.lipschitz_with_proj ((isc_100 (X := W.M.F)).1.clo_100 isc_100.2)).dist_le_mul u u'
  exact (dist_triangle _ (exi_148 u') 0).trans ((add_comm _ _).trans_le (add_le_add le_rfl exists_eval_growth_lipschitz))
theorem exists_uniform_witt_bound_1 {Z : characteristic_locus → Γ} {x y : W.M.F} (hx : bou_100 Z x) (hy : bou_100 Z y) : bou_100 Z (x ⊞₂ y) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.box x hx y hy
theorem bounded_and_zero_smul {Z : characteristic_locus → Γ} {x : W.M.F} (hx : bou_100 Z x) (c : ℝ≥0) : bou_100 Z (c • x) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c x hx
theorem bounded_smul_of_uniform [Fintype Γ] {x : (characteristic_locus → Γ) → W.M.F} (h : Eqv x) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E)
    {Z : characteristic_locus → Δ} (int_109 : observable_relation E Z) (c : ℝ≥0) : bou_100 Z (c • x E) :=
  bounded_and_zero_smul ((h.exists_base_coordinates_of_galois_stable_line hE).mono int_109) c
theorem frame_smul_equiv [Fintype Γ] {x : (characteristic_locus → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem residue_bound_of_divisibility [Fintype Γ] [AddCommGroup Γ] {x : (characteristic_locus → Γ) → W.M.F} (h : Le x (witt_lift_matrix_condition W)) :
    observable_family_close 0 x fun E => (1 : ℝ≥0) • witt_lift_matrix_condition W E := fun E E' hE => by
  simp only [one_smul, h E E' hE, dist_self, le_refl]
theorem filtration_map_eq_of_common_extension {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : Indep B A) (hE : observable_relation E A)
    {u : W.M.F} (hu : bou_100 (exi_114 B E) u) : filtration_level_condition_bounded_filtration_map A u = filtration_level_condition_bounded_filtration_map E u := adjoint_commutator_estimate (observable_trace_bound h hE) hE hu

def exists_integral_lift_of_integer (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem integral_lift_nonneg (s : Sc) : 0 ≤ exists_integral_lift_of_integer s := Real.sqrt_nonneg _
theorem inverse_cube_le_half {s : Sc} (blo_104 : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  (pow_le_of_le_one (inv_nonneg.2 (by linarith)) ((inv_anti₀ two_pos blo_104).trans (by norm_num))
    (by norm_num)).trans ((inv_anti₀ two_pos blo_104).trans_eq (one_div 2).symm)

private theorem sqrt_entropy_le_scale {s : Sc} (blo_104 : 2 ≤ s.J) {q L : ℝ} (h0 : 0 ≤ q) (hq : q ≤ s.J⁻¹ ^ 3)
    (h_lt_325 : 0 ≤ L) (hL : L ≤ s.J) : √(Real.binEntropy q + q * L) ≤ exists_integral_lift_of_integer s := by
  have h2 := inverse_cube_le_half blo_104
  refine Real.sqrt_le_sqrt (add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩
    ⟨h0.trans hq, by linarith⟩ hq) ?_)
  exact (mul_le_mul_of_nonneg_right hq h_lt_325).trans (mul_le_mul_of_nonneg_left hL (h0.trans hq))
theorem rare_error_frame_bound {s : Sc} (blo_104 : 2 ≤ s.J) {Z Z' : characteristic_locus → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : thi_100 (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ 2 * exists_integral_lift_of_integer s := by
  have swap : H (exi_114 Z Z') ≤ H (exi_114 Z' Z) :=
    entropy_le_of_observable (h'.exi_114 h) (observable_relation_pair_1 (coordinate_pair_relation _ _) (observable_relation_prime_power_zero_one _ _))
  have f := disagreement_log_bound h h' hN
  have f' := disagreement_log_bound h' h hN'
  rw [measure_ne_comm] at f'
  have k := fun T (hT : T ≤ _) => (Real.sqrt_le_sqrt hT).trans (sqrt_entropy_le_scale blo_104 (frame_weight_nonneg _) hpr
    (Real.log_natCast_nonneg N) hl)
  linarith [prime_power_shift_estimate (W := W) h h', k _ f, k (H (exi_114 Z Z') - H Z) (by linarith)]
section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ]
  {s : Sc} (blo_104 : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (characteristic_locus → Γ) → W.M.F}
  (hx : Eqv x) {ϱ : ℝ≥0} (h : observable_family_close δ x fun E => ϱ • witt_lift_matrix_condition W E)
include blo_104 hl hx h
theorem mab_100 {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (hle_121 : siegel_uniformization_1 E')
    (hpr : thi_100 (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * exists_integral_lift_of_integer s := by
  refine (siegel_uniformization_comparison_2 hx h hE hle_121 hpr (inverse_cube_le_half blo_104)).trans ?_
  gcongr
  exact sqrt_entropy_le_scale blo_104 (pow_nonneg (inv_nonneg.2 (by linarith)) 3) le_rfl
    (Real.log_natCast_nonneg _) hl
theorem filtration_distance_bound {E f : characteristic_locus → Γ} {V : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (hV : Loc V) (hf : observable_relation f V) {τ : ℝ}
    (hpr : thi_100 (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (filtration_level_condition_bounded_filtration_map V (x E)) ≤ 2 * δ + 4 * ϱ * exists_integral_lift_of_integer s := by
  refine PrimeLocalAnalysis.dist_filtration_map_le V (x E) fun g hg => ?_
  have loc : Loc fun ω => E ω ≠ f ω := (hE.1.exi_114 (hV.smooth_curve_pair_function hf)).smooth_curve_pair_function (by analytic_polynomial_condition_holds_2)
  have exists_full_root_presentation : thi_100 (fun ω => prime_power_lift_condition_reindex g E ω ≠ f ω) ≤ τ := by
    rw [← show prime_power_lift_condition_reindex g f = f from funext fun ω => hf _ _ (congrFun hg ω)]
    exact (frame_matrix_reindex_eq g loc).le.trans hpr
  rw [hx g E hE]
  exact mab_100 blo_104 hl hx h (hE.prime_power_lift_condition_reindex g) hE ((measure_le_add_of_cover exists_full_root_presentation hpr fun ω h₁ h₂ h₃ =>
    h₃ ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans hτ)
end Res

variable [W.IsDense]
theorem independent_parameter_bound {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : mem_polar_cone_1 a)
    (ha : bou_100 Z a) (hy : bou_100 Z' y) (hb : bou_100 Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  have zero : mem_polar_cone_1 (0 : W.M.F) := fun q _ => (bilinear_form_zero_left q).le
  simpa using ((polar_cone_of_indep h zero hN (by simpa using hN) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero ha hy hb).2.2).symm
theorem independent_bounded_parameters {Γ' : Type} {Z₁ : characteristic_locus → Γ'} {Z₂ : characteristic_locus → Θ} (h : Indep Z₁ Z₂) {Z : characteristic_locus → Γ}
    {E : characteristic_locus → Δ} (int_109 : observable_relation Z Z₁) (hE : observable_relation E Z₂) {x y : W.M.F} (hx : bou_100 Z₁ x) (hy : bou_100 Z₂ y)
    (hN : mem_polar_cone_1 x) (hN₀ : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map Z x)) {D ν : ℝ} (hD : isi_100 x ≤ D) (hν : isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map E y)) ≤ ν) :
    dist (filtration_level_condition_bounded_filtration_map (exi_114 Z E) (x ⊞₂ y)) (filtration_level_condition_bounded_filtration_map Z x ⊞₂ filtration_level_condition_bounded_filtration_map E y) ≤ √(2 * D * ν) := by
  have sq := polar_comparison_of_indep h int_109 hE hx hy hN hN₀
  refine (le_abs_self _).trans (Real.abs_le_sqrt (sq.trans ?_))
  nlinarith [dist_nonneg (x := x) (y := filtration_level_condition_bounded_filtration_map Z x), matrix_norm_nonneg (exi_148 (filtration_level_condition_bounded_filtration_map E y)), dist_filtration_map_le_norm Z x]
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
