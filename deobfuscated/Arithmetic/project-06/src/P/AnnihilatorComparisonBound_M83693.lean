module

public import P.BoundedFiltration_M26432
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FilteredRingEstimates
open MetricCone Con_101 Mri_100
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

private theorem annihilator_comparison_bound {x y : Mri_100 L} {x' y' : Mri_100 L'} {R δ : ℝ} (hx : x.BoundedFiltration R) (hy : y.BoundedFiltration R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    exists_monic_annihilator_of_commute x y r ≤ exists_monic_annihilator_of_commute x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => ree_100 ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    ree_100 (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute,
      ← integral_add (integrable_shifted_step_pairing x' y' r hr.le) int]
    refine integral_mono (integrable_shifted_step_pairing x y r hr.le) ((integrable_shifted_step_pairing x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using rel_nonneg _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_shifted_step_pairing x y r hr.le) (integrable_shifted_step_pairing x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using rel_nonneg _ _

private theorem tail_integral_comparison {x y : Mri_100 L} {x' y' : Mri_100 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.BoundedFiltration R)
    (hy : y.BoundedFiltration R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, exists_monic_annihilator_of_commute x y r ≤ (∫ r in Ioi 0, exists_monic_annihilator_of_commute x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrable_on_positive_ray x' y') int]
  exact setIntegral_mono_on (integrable_on_positive_ray x y) ((integrable_on_positive_ray x' y').add int) measurableSet_Ioi
    fun r hr => annihilator_comparison_bound hx hy h hr

private theorem symmetric_tail_integral_bound (x y : Mri_100 L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, exists_monic_annihilator_of_commute x y r) + ∫ r in Ioi 0, exists_monic_annihilator_of_commute y x r) := by
  have nonneg : ∀ x y : Mri_100 L, 0 ≤ ∫ r in Ioi 0, exists_monic_annihilator_of_commute x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => rel_nonneg _ _
  rw [dist_eq_sqrt_integral, integral_add (integrable_on_positive_ray x y) (integrable_on_positive_ray y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem relative_step_comparison {x y : Mri_100 L} {x' y' : Mri_100 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.BoundedFiltration R)
    (hy : y.BoundedFiltration R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [symmetric_tail_integral_bound, symmetric_tail_integral_bound]
  linarith [tail_integral_comparison hR hx hy h, tail_integral_comparison hR hy hx h']

theorem relation_le_model_relation_add_value (O S T : L) : rel S T ≤ rel (valuation_model_of_spanning_family O ⊤ S) (valuation_model_of_spanning_family O ⊤ T) + val O := by
  have e : rel (valuation_model_of_spanning_family O ⊤ S) (valuation_model_of_spanning_family O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := rel_triangle_1 S (T ⊔ O) T
  have h₂ := rel_monotone_left (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := relation_join_bound T O T
  have h₄ := CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (O ⊓ T)
  rw [ree_100 le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem dist_approx_of_small_valuation (x y : Mri_100 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (exists_residue_specialization O ⊤ x) (exists_residue_specialization O ⊤ y) + ε := by
  have mab_100 : ∀ z : Mri_100 L, ∀ᶠ R : ℝ≥0 in atTop, dist (prime_weight_bound_of_uniform_estimate R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_filtration_approx z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((mab_100 x).and (mab_100 y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one O]
  have sq := relative_step_comparison (x' := exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R x)) (y' := exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R y)) R.coe_nonneg
    (bounded_filtration_truncate x R) (bounded_filtration_truncate y R) (fun _ _ => relation_le_model_relation_add_value O _ _) fun _ _ => relation_le_model_relation_add_value O _ _
  have bounded : dist (prime_weight_bound_of_uniform_estimate R x) (prime_weight_bound_of_uniform_estimate R y) ≤ dist (exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R x)) (exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R x)) (y := exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R y))) hε.le
    linarith [add_sq (dist (exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R x)) (exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R y))) (ε / 5)]
  have exists_eval_growth_lipschitz : ∀ z z' : Mri_100 L, dist (exists_residue_specialization O ⊤ z) (exists_residue_specialization O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (lipschitz_with_one_specialization O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (prime_weight_bound_of_uniform_estimate R x) (prime_weight_bound_of_uniform_estimate R y) y
  have h₂ := dist_triangle4 (exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R x)) (exists_residue_specialization O ⊤ x) (exists_residue_specialization O ⊤ y) (exists_residue_specialization O ⊤ (prime_weight_bound_of_uniform_estimate R y))
  have h₃ := exists_eval_growth_lipschitz y (prime_weight_bound_of_uniform_estimate R y)
  rw [dist_comm x (prime_weight_bound_of_uniform_estimate R x)] at h₁
  rw [dist_comm y (prime_weight_bound_of_uniform_estimate R y)] at h₃
  linarith [exists_eval_growth_lipschitz (prime_weight_bound_of_uniform_estimate R x) x]

theorem cone_midpoint_dist_bound {X Y : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] [MetricSpace Y] [MetricCone Y]
    [Had_100 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have mat_110 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (Had_100.dist_interpolate_1 x y mat_110))
  have h₂ := (hf _ _).trans_eq (Had_100.dist_segment_right_1 x y mat_110)
  have cn := Had_100.dist_midpoint_sq_le (f x) (f y) (f (Had_100.exists_iterate_stable_prime_subset x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, MetricCone.dist_smul_smul, Had_100.mid, NNReal.coe_ofNat]
  nlinarith

end Ari_102.FilteredRingEstimates
