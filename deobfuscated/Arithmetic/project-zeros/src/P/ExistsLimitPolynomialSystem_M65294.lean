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

private theorem one_point_factor_ne_zero (s : OnePoint K) : field_range_le_of_ratios_generate s ≠ 0 := by
  cases s <;> simp [field_range_le_of_ratios_generate, Prod.ext_iff]

private theorem projective_first_row_dot_eq_zero (s : OnePoint K) : projective_point_matrix s 0 0 * (field_range_le_of_ratios_generate s).1 + projective_point_matrix s 0 1 * (field_range_le_of_ratios_generate s).2 = 0 := by
  cases s <;> simp [projective_point_matrix, field_range_le_of_ratios_generate]

theorem projective_cross_products_ne {v w : OnePoint K} (h : v ≠ w) :
    projective_point_matrix v 0 0 * projective_point_matrix w 0 1 ≠ projective_point_matrix v 0 1 * projective_point_matrix w 0 0 := by
  cases v <;> cases w <;> simp_all [projective_point_matrix, eq_comm]

def exists_limit_polynomial_system (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (R : ℕ) : Data_1 M k where
  g v := projective_point_matrix (nd v)
  det v := by cases nd v <;> simp [projective_point_matrix, Matrix.det_fin_two]
  exists_uniform_weight_relation _ _ h := projective_cross_products_ne (nd.injective.ne h)
  z v := filtration_eq_self_of_bounded R (y v)
  R _ := R
  int _ := bounded_integral_filtration_of_element _ _

theorem fraction_generator_vanishes (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (R : ℕ) (v : Fin k) :
    (exists_limit_polynomial_system nd y R).polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0 := projective_first_row_dot_eq_zero (nd v)

theorem first_row_proportional {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem injective_of_coordinate_vanishing (D : Data_1 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun eva_108 => ?_
  obtain ⟨c, hc⟩ := first_row_proportional (D.det v) (one_point_factor_ne_zero (nd w)) (hvw ▸ hg v) (hg w)
  apply D.exists_uniform_weight_relation eva_108
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem truncate_zero (R : ℕ) : filtration_eq_self_of_bounded R (0 : M.F) = 0 := (is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.mono (Nat.zero_le R)).filtration_eq_self_of_bounded

theorem truncate_mono (R : ℕ) {x y : M.F} (h : x ≤ y) : filtration_eq_self_of_bounded R x ≤ filtration_eq_self_of_bounded R y := fun a => by
  simp only [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step]
  exact Mri_100.prime_weight_mono _ h _

theorem finite_rank_measure_comparison_1 {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) (R : ℕ) (x : M.F) :
    Fin_101.map_mem_cone_of_maps_generators φ hφ (filtration_eq_self_of_bounded R x) = filtration_eq_self_of_bounded R (Fin_101.map_mem_cone_of_maps_generators φ hφ x) := by
  rw [filtration_eq_self_of_bounded, filtration_eq_self_of_bounded, ← Fin_101.map_prime_weight]
  exact Mri_100.ext (funext fun a => rfl)

variable [Infinite K]

theorem data_embedding_compatibility (D : Data_1 M k) (D' : Data_1 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) (hg' : ∀ v, D'.polynomial_expression_bound_map_of_monomials (e v) (field_range_le_of_ratios_generate (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.exi_107.exi_113 (c • p) = D.exi_107.exi_113 p := by
  simpa using data_reindex_shift D D' e (fun _ => 0)
    (fun v => first_row_proportional (D.det v) (one_point_factor_ne_zero (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def interpolate_filtration (nd : Fin k ↪ OnePoint K) (y : Fin k → BoundedLieFiltration M) (R : ℕ) (s : OnePoint K) : BoundedLieFiltration M := (exists_limit_polynomial_system nd y R).exi_107.exi_113 (field_range_le_of_ratios_generate s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → BoundedLieFiltration M) (R R' : ℕ) (s : OnePoint K)

theorem fiber_eq_interpolate_filtration (D : Data_1 M k) (hg : ∀ v, D.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0) (hz : ∀ v, D.z v = filtration_eq_self_of_bounded R (y v)) :
    D.exi_107.exi_113 (field_range_le_of_ratios_generate s) = interpolate_filtration nd y R s := by
  simpa [interpolate_filtration] using data_embedding_compatibility (exists_limit_polynomial_system nd y R) D (.refl _) (fraction_generator_vanishes nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (field_range_le_of_ratios_generate s) one_ne_zero

theorem interpolate_filtration_congr {eq_zero_of_pairing_vanishes_1 : Fin k' ↪ OnePoint K} {y' : Fin k' → BoundedLieFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, eq_zero_of_pairing_vanishes_1 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : interpolate_filtration eq_zero_of_pairing_vanishes_1 y' R s = interpolate_filtration nd y R s := by
  simpa [interpolate_filtration] using data_embedding_compatibility (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y' R) e (fraction_generator_vanishes nd y R)
    (fun v => hn v ▸ fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y' R (e v)) (fun v => congrArg (filtration_eq_self_of_bounded R) (hy v))
    (fun w hw => (congrArg (filtration_eq_self_of_bounded R) (h0 w hw)).trans (truncate_zero R)) (field_range_le_of_ratios_generate s) one_ne_zero

theorem dist_interpolate_le_1 : dist (interpolate_filtration nd y R s) (interpolate_filtration nd y' R' s) ≤ ∑ v, dist (filtration_eq_self_of_bounded R (y v)) (filtration_eq_self_of_bounded R' (y' v)) :=
  dist_eval_le_sum_dist (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd y' R') rfl (field_range_le_of_ratios_generate s) (one_point_factor_ne_zero s)

theorem sum_pairing_le_interpolation (u : BoundedLieFiltration M) : ∑ v, matrix_family_bilinear_form (filtration_eq_self_of_bounded R (y v)) u ≤ matrix_family_bilinear_form (interpolate_filtration nd y R s) u := weighted_atlas_transform.localized_indicator_weight_sub_eq (exists_limit_polynomial_system nd y R) (field_range_le_of_ratios_generate s) (one_point_factor_ne_zero s) u

theorem interpolation_degree_eq_sum : (interpolate_filtration nd y R s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (filtration_eq_self_of_bounded R (y v)).mul_volume_ball_le_lintegral_of_circle_average := (exists_limit_polynomial_system nd y R).projection_weight_eq_sum_1 (one_point_factor_ne_zero s)

theorem interpolation_step_value_independent (s' : OnePoint K) (a : ℝ) : val ((interpolate_filtration nd y R s).step a) = val ((interpolate_filtration nd y R s').step a) := by
  simp only [interpolate_filtration, Data_1.binary_monomial_pushforward]
  exact (SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero s)).trans (SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero s')).symm

theorem interpolate_mono (h : ∀ v, y v ≤ y' v) : interpolate_filtration nd y R s ≤ interpolate_filtration nd y' R s := fun a => by
  simp only [interpolate_filtration, FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact SaturatedSiegelFamilyData.fiber_bound_mono (aggregate_step_mono (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd y' R) rfl (fun v => truncate_mono R (h v)) a) _

theorem interpolate_shift (q : Fin k → ℤ) (h : ∀ v, filtration_eq_self_of_bounded R' (y' v) = (filtration_eq_self_of_bounded R (y v)).represents_ultralimit_scalar_action (q v)) :
    interpolate_filtration nd y' R' s = (interpolate_filtration nd y R s).represents_ultralimit_scalar_action (∑ v, q v : ℤ) := by
  simpa [interpolate_filtration] using data_reindex_shift (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (field_range_le_of_ratios_generate s) 1 one_ne_zero

theorem interpolate_map {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    interpolate_filtration nd (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (y v)) R s = Fin_101.map_mem_cone_of_maps_generators φ hφ (interpolate_filtration nd y R s) :=
  finite_rank_multiplier_criterion φ hφ (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system nd (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (y v)) R) rfl
    (fun v => (finite_rank_measure_comparison_1 φ hφ R (y v)).symm) (field_range_le_of_ratios_generate s)

theorem interpolate_pair (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → BoundedLieFiltration M) :
    interpolate_filtration nd y R s = filtration_eq_self_of_bounded R (y 0) ⊞₂ filtration_eq_self_of_bounded R (y 1) :=
  pair_specialization_eq_sum (exists_limit_polynomial_system nd y R) (field_range_le_of_ratios_generate s) (one_point_factor_ne_zero s)

theorem interpolate_single (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → BoundedLieFiltration M) : interpolate_filtration nd y R s = filtration_eq_self_of_bounded R (y 0) := fiber_eq_at_nonzero (exists_limit_polynomial_system nd y R) (field_range_le_of_ratios_generate s) (one_point_factor_ne_zero s)

theorem interpolate_filtration_empty (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → BoundedLieFiltration M) : interpolate_filtration nd y R s = 0 := fiber_value_eq_zero (exists_limit_polynomial_system nd y R) (field_range_le_of_ratios_generate s) (one_point_factor_ne_zero s)

omit [Infinite K] in
def move (D : Data_1 M k) (γ : GL (Fin 2) K) : Data_1 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  exists_uniform_weight_relation v w h e := D.exists_uniform_weight_relation h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem exists_smul_projective_repr [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (field_range_le_of_ratios_generate s).1 + γ 0 1 * (field_range_le_of_ratios_generate s).2,
      γ 1 0 * (field_range_le_of_ratios_generate s).1 + γ 1 1 * (field_range_le_of_ratios_generate s).2) =
      c • field_range_le_of_ratios_generate (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, field_range_le_of_ratios_generate]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, field_range_le_of_ratios_generate, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, field_range_le_of_ratios_generate]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, field_range_le_of_ratios_generate, mul_div_cancel₀]

theorem interpolate_filtration_gl_action [DecidableEq K] (γ : GL (Fin 2) K) {eq_zero_of_pairing_vanishes_1 : Fin k ↪ OnePoint K} (h : ∀ v, eq_zero_of_pairing_vanishes_1 v = γ • nd v) :
    interpolate_filtration eq_zero_of_pairing_vanishes_1 y R (γ • s) = interpolate_filtration nd y R s := by
  have hE : ∀ v, (move (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) γ).polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := exists_smul_projective_repr γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have wed_100 := projective_first_row_dot_eq_zero (eq_zero_of_pairing_vanishes_1 v)
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, move, exists_limit_polynomial_system, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at wed_100 ⊢
    linear_combination projective_point_matrix (γ • nd v) 0 0 * hc.1 + projective_point_matrix (γ • nd v) 0 1 * hc.2 + c * wed_100
  obtain ⟨c, hc₀, hc⟩ := exists_smul_projective_repr γ s
  have h₁ := matrix_action_on_pair (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) (move (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (field_range_le_of_ratios_generate s)
  rw [hc] at h₁
  have h₂ := data_embedding_compatibility (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y R) (.refl _) (fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y R)
    (fraction_generator_vanishes eq_zero_of_pairing_vanishes_1 y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (field_range_le_of_ratios_generate (γ • s)) hc₀
  rw [← fiber_eq_interpolate_filtration nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem frobenius_up_coe (e : ℕ) (a : K) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [ThresholdIndexedPath.up, ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem frobenius_projective_coordinates (e : ℕ) (s : OnePoint K) :
    ((field_range_le_of_ratios_generate s).1 ^ p ^ e, (field_range_le_of_ratios_generate s).2 ^ p ^ e) = field_range_le_of_ratios_generate ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [field_range_le_of_ratios_generate, ThresholdIndexedPath.up, hp]
  | coe a => rw [frobenius_up_coe]; simp [field_range_le_of_ratios_generate]

omit [Infinite K] in
private theorem frobenius_projective_matrix_apply (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    projective_point_matrix ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e s) 0 i = projective_point_matrix s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [projective_point_matrix, ThresholdIndexedPath.up, zero_pow hq]
  | coe a =>
    rw [frobenius_up_coe]
    fin_cases i
    · simp [projective_point_matrix]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem interpolate_prime_smul (e : ℕ) {eq_zero_of_pairing_vanishes_1 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e (eq_zero_of_pairing_vanishes_1 v))
    (hz : ∀ v, filtration_eq_self_of_bounded R' (y' v) = (p : ℝ≥0) ^ e • filtration_eq_self_of_bounded R (y v)) :
    interpolate_filtration eq_zero_of_pairing_vanishes_1 y' R' s = (p : ℝ≥0) ^ e • interpolate_filtration nd y R ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).up e s) := by
  unfold interpolate_filtration
  rw [← frobenius_projective_coordinates]
  exact weighted_atlas_transform.frobenius_scaling_of_pow_mem_subring p e (exists_limit_polynomial_system nd y R) (exists_limit_polynomial_system eq_zero_of_pairing_vanishes_1 y' R') (field_range_le_of_ratios_generate s) (one_point_factor_ne_zero s)
    (fun v i => (congrArg (fun t => projective_point_matrix t 0 i) (h v)).trans (frobenius_projective_matrix_apply p e (eq_zero_of_pairing_vanishes_1 v) i)) hz

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure
