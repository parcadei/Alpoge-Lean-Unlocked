module

public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.StepValLeShiftAddDist_M26886

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMeasure
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k k' : ℕ}

theorem projective_cross_products_ne {v w : OnePoint K} (h : v ≠ w) :
    projective_point_matrix v 0 0 * projective_point_matrix w 0 1 ≠ projective_point_matrix v 0 1 * projective_point_matrix w 0 0 := by
  cases v <;> cases w <;> simp_all [projective_point_matrix, eq_comm]

def exists_limit_polynomial_system (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (R : ℕ) : Data_1 M k where
  g v := projective_point_matrix (nd v)
  det v := by rw [det_projective_point_matrix]; exact one_ne_zero
  exists_uniform_weight_relation _ _ h := projective_cross_products_ne (nd.injective.ne h)
  z v := filtration_eq_self_of_bounded R (y v)
  R _ := R
  int _ := bounded_integral_filtration_of_element R _

theorem fraction_generator_vanishes (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (R : ℕ) (v : Fin k) :
    (exists_limit_polynomial_system nd y R).polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0 := (projective_row_vanishes_iff _ _).2 rfl

theorem first_row_proportional {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem injective_of_coordinate_vanishing (D : Data_1 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra eva_108
  obtain ⟨c, hc⟩ := first_row_proportional (g' := D.g w) (D.det v) (one_point_factor_ne_zero (nd v)) (hg v) (e ▸ hg w)
  refine D.exists_uniform_weight_relation eva_108 ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem truncate_zero (R : ℕ) : filtration_eq_self_of_bounded R (0 : M.F) = 0 := (is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.mono R.zero_le).filtration_eq_self_of_bounded

theorem truncate_mono (R : ℕ) {x y : M.F} (h : x ≤ y) : filtration_eq_self_of_bounded R x ≤ filtration_eq_self_of_bounded R y :=
  fun _ => Mri_100.prime_weight_mono _ h _

theorem finite_rank_measure_comparison_1 {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) (R : ℕ) (x : M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ hφ (filtration_eq_self_of_bounded R x) = filtration_eq_self_of_bounded R (Fin_101.map_mem_cone_of_maps_generators φ hφ x) := by
  rw [filtration_eq_self_of_bounded, filtration_eq_self_of_bounded, ← Fin_101.map_prime_weight]
  rfl

variable [Infinite K]

theorem data_embedding_compatibility (D : Data_1 M k) (D' : Data_1 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) (hg' : ∀ v, D'.polynomial_expression_bound_map_of_monomials (e v) (field_range_le_of_ratios_generate (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.exi_107.exi_113 (c • p) = D.exi_107.exi_113 p := by
  simpa using data_reindex_shift D D' e 0 (fun v => first_row_proportional (D.det v) (one_point_factor_ne_zero _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def interpolate_filtration (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (R : ℕ) (s : OnePoint K) : BoundedLieFiltration M := (exists_limit_polynomial_system nd y R).exi_107.exi_113 (field_range_le_of_ratios_generate s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → BoundedLieFiltration M) (R R' : ℕ) (s : OnePoint K)

theorem fiber_eq_interpolate_filtration (D : Data_1 M k) (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) (hz : ∀ v, D.z v = filtration_eq_self_of_bounded R (y v)) :
    D.exi_107.exi_113 (field_range_le_of_ratios_generate s) = interpolate_filtration nd y R s := by
  simpa [interpolate_filtration] using data_embedding_compatibility (exists_limit_polynomial_system nd y R) D (.refl _) (fraction_generator_vanishes nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (field_range_le_of_ratios_generate s) one_ne_zero

theorem interpolate_filtration_congr {eq_zero_of_pairing_vanishes_1 : Fin k' ↪ OnePoint K} {y' : Fin k' → BoundedLieFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, eq_zero_of_pairing_vanishes_1 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : interpolate_filtration eq_zero_of_pairing_vanishes_1 y' R s = interpolate_filtration nd y R s := by
  simpa [interpolate_filtration] using data_embedding_compatibility (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y' R) e (fraction_generator_vanishes nd y R)
    (fun v => hn v ▸ fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y' R (e v))
    (fun v => congrArg (filtration_eq_self_of_bounded R) (hy v)) (fun w hw => (congrArg (filtration_eq_self_of_bounded R) (h0 w hw)).trans (truncate_zero R))
    (field_range_le_of_ratios_generate s) one_ne_zero

theorem dist_interpolate_le_1 : dist (interpolate_filtration nd y R s) (interpolate_filtration nd y' R' s) ≤ ∑ v, dist (filtration_eq_self_of_bounded R (y v)) (filtration_eq_self_of_bounded R' (y' v)) :=
  dist_eval_le_sum_dist (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd y' R') rfl _ (one_point_factor_ne_zero s)

theorem sum_pairing_le_interpolation (u : BoundedLieFiltration M) : ∑ v, matrix_family_bilinear_form (filtration_eq_self_of_bounded R (y v)) u ≤ matrix_family_bilinear_form (interpolate_filtration nd y R s) u :=
  localized_indicator_weight_sub_eq (exists_limit_polynomial_system nd y R) _ (one_point_factor_ne_zero s) u

theorem interpolation_degree_eq_sum : (interpolate_filtration nd y R s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (filtration_eq_self_of_bounded R (y v)).mul_volume_ball_le_lintegral_of_circle_average := (exists_limit_polynomial_system nd y R).projection_weight_eq_sum_1 (one_point_factor_ne_zero s)

theorem interpolation_step_value_independent (s' : OnePoint K) (a : ℝ) : val ((interpolate_filtration nd y R s).step a) = val ((interpolate_filtration nd y R s').step a) :=
  (SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero s)).trans (SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero s')).symm

theorem interpolate_mono (h : ∀ v, y v ≤ y' v) : interpolate_filtration nd y R s ≤ interpolate_filtration nd y' R s := fun a =>
  SaturatedSiegelFamilyData.fiber_bound_mono (aggregate_step_mono (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd y' R) rfl (fun v => truncate_mono R (h v)) a) _

theorem interpolate_shift (q : Fin k → ℤ) (h : ∀ v, filtration_eq_self_of_bounded R' (y' v) = (filtration_eq_self_of_bounded R (y v)).represents_ultralimit_scalar_action (q v)) :
    interpolate_filtration nd y' R' s = (interpolate_filtration nd y R s).represents_ultralimit_scalar_action (∑ v, q v : ℤ) := by
  simpa [interpolate_filtration] using data_reindex_shift (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (field_range_le_of_ratios_generate s) 1 one_ne_zero

theorem interpolate_map {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    interpolate_filtration nd (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (y v)) R s = Fin_101.map_mem_cone_of_maps_generators φ hφ (interpolate_filtration nd y R s) :=
  finite_rank_multiplier_criterion φ hφ (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd _ R) rfl (fun v => (finite_rank_measure_comparison_1 φ hφ R (y v)).symm) _

theorem interpolate_pair (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → BoundedLieFiltration M) :
    interpolate_filtration nd y R s = filtration_eq_self_of_bounded R (y 0) ⊞₂ filtration_eq_self_of_bounded R (y 1) := pair_specialization_eq_sum (exists_limit_polynomial_system nd y R) _ (one_point_factor_ne_zero s)

theorem interpolate_single (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → BoundedLieFiltration M) : interpolate_filtration nd y R s = filtration_eq_self_of_bounded R (y 0) :=
  fiber_eq_at_nonzero (exists_limit_polynomial_system nd y R) _ (one_point_factor_ne_zero s)

theorem interpolate_filtration_empty (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → BoundedLieFiltration M) : interpolate_filtration nd y R s = 0 :=
  fiber_value_eq_zero (exists_limit_polynomial_system nd y R) _ (one_point_factor_ne_zero s)

omit [Infinite K] in
def move (D : Data_1 M k) (γ : GL (Fin 2) K) : Data_1 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  exists_uniform_weight_relation v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.exists_uniform_weight_relation h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem interpolate_filtration_gl_action [DecidableEq K] (γ : GL (Fin 2) K) {eq_zero_of_pairing_vanishes_1 : Fin k ↪ OnePoint K} (h : ∀ v, eq_zero_of_pairing_vanishes_1 v = γ • nd v) :
    interpolate_filtration eq_zero_of_pairing_vanishes_1 y R (γ • s) = interpolate_filtration nd y R s := by
  rw [← fiber_eq_interpolate_filtration nd y R s (move (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) γ) (fun v => ?_) fun _ => rfl,
    matrix_action_on_pair (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) (move (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := exists_smul_projective_repr γ s
    rw [e]
    exact (data_embedding_compatibility _ _ (.refl _) (fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y R) (fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := exists_smul_projective_repr γ (nd v)
    have h₀ := fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R).g v 0 0 * h₁ + (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem frobenius_up_coe (e : ℕ) (a : K) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem interpolate_prime_smul (e : ℕ) {eq_zero_of_pairing_vanishes_1 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e (eq_zero_of_pairing_vanishes_1 v))
    (hz : ∀ v, filtration_eq_self_of_bounded R' (y' v) = (p : ℝ≥0) ^ e • filtration_eq_self_of_bounded R (y v)) :
    interpolate_filtration eq_zero_of_pairing_vanishes_1 y' R' s = (p : ℝ≥0) ^ e • interpolate_filtration nd y R ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : field_range_le_of_ratios_generate ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e s) = ((field_range_le_of_ratios_generate s).1 ^ p ^ e, (field_range_le_of_ratios_generate s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [field_range_le_of_ratios_generate, ThresholdIndexedPath.up, ne]
    | coe a => simp [frobenius_up_coe, field_range_le_of_ratios_generate]
  rw [interpolate_filtration, interpolate_filtration, exists_ad_nilpotent_eigenvector_of_row_pairings]
  refine frobenius_scaling_of_pow_mem_subring p e (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y' R') _ (one_point_factor_ne_zero s) (fun v a => ?_) hz
  simp only [exists_limit_polynomial_system, h]
  cases eq_zero_of_pairing_vanishes_1 v with
  | infty => fin_cases a <;> simp [projective_point_matrix, ThresholdIndexedPath.up, ne]
  | coe b => fin_cases a <;> simp [frobenius_up_coe, projective_point_matrix, ← iterateFrobenius_def]

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure
