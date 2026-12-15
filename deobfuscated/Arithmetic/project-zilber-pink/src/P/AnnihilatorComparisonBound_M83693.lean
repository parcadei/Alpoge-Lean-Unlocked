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

private theorem annihilator_bound_comparison {x y : Mri_100 L} {x' y' : Mri_100 L'} {R δ : ℝ} (hx : x.BoundedFiltration R) (hy : y.BoundedFiltration R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    exists_monic_annihilator_of_commute x y r ≤ exists_monic_annihilator_of_commute x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc exists_monic_annihilator_of_commute x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => rel_nonneg _ _)
            ((integrable_shifted_step_pairing x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, ree_100 (out a ha)]
            exact rel_nonneg _ _
      _ = exists_monic_annihilator_of_commute x' y' r + 2 * R * δ := by
          rw [integral_add (integrable_shifted_step_pairing x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold Mri_100.exists_monic_annihilator_of_commute
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : exists_monic_annihilator_of_commute x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => ree_100 (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact filtration_comparison_nonneg _ _ _

private theorem tail_integral_comparison {x y : Mri_100 L} {x' y' : Mri_100 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.BoundedFiltration R)
    (hy : y.BoundedFiltration R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, exists_monic_annihilator_of_commute x y r ≤ (∫ r in Ioi 0, exists_monic_annihilator_of_commute x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, exists_monic_annihilator_of_commute x y r
      ≤ ∫ r in Ioi 0, (exists_monic_annihilator_of_commute x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (integrable_on_positive_ray x y) ((integrable_on_positive_ray x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => annihilator_bound_comparison hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, exists_monic_annihilator_of_commute x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (integrable_on_positive_ray x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem symmetric_tail_integral_bound {M : Type*} [CompleteValuedLattice M] (x y : Mri_100 M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, exists_monic_annihilator_of_commute x y r) + ∫ r in Ioi 0, exists_monic_annihilator_of_commute y x r) := by
  rw [dist_eq_sqrt_integral, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (filtration_comparison_nonneg _ _ _) (filtration_comparison_nonneg _ _ _))),
    integral_add (integrable_on_positive_ray x y) (integrable_on_positive_ray y x)]

theorem relative_step_comparison {x y : Mri_100 L} {x' y' : Mri_100 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.BoundedFiltration R)
    (hy : y.BoundedFiltration R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [symmetric_tail_integral_bound, symmetric_tail_integral_bound]
  linarith [tail_integral_comparison hR hx hy h, tail_integral_comparison hR hy hx h']

theorem relation_le_model_relation_add_value (O S T : L) : rel S T ≤ rel (valuation_model_of_spanning_family O ⊤ S) (valuation_model_of_spanning_family O ⊤ T) + val O := by
  have e : rel (valuation_model_of_spanning_family O ⊤ S) (valuation_model_of_spanning_family O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [Con_101.rel, CompleteValuedLattice.interval_value_formula, CompleteValuedLattice.interval_value_formula, sub_sub_sub_cancel_right]; rfl
  have k := rel_eq_val_sup_sub (S ⊔ O) (T ⊔ O)
  rw [Con_101.rel] at k
  rw [e, inf_top_eq, inf_top_eq, rel_eq_val_sup_sub S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    Con_101.val_mono (sup_le_sup le_sup_left le_sup_left)
  linarith [Con_101.sym_101 T O, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (T ⊓ O)]

theorem dist_approx_of_small_valuation (x y : Mri_100 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (exists_residue_specialization O ⊤ x) (exists_residue_specialization O ⊤ y) + ε := by
  obtain ⟨n, hxn, h_loc_7254⟩ : ∃ n : ℕ, dist x (x.prime_weight_bound_of_uniform_estimate n) < ε / 8 ∧ dist y (y.prime_weight_bound_of_uniform_estimate n) < ε / 8 :=
    (((tendsto_dist_approx_zero x).eventually (gt_mem_nhds (by positivity))).and
      ((tendsto_dist_approx_zero y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with h_loc_18331
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := relative_step_comparison (x' := exists_residue_specialization O ⊤ (x.prime_weight_bound_of_uniform_estimate n)) (y' := exists_residue_specialization O ⊤ (y.prime_weight_bound_of_uniform_estimate n)) hR
    (bounded_filtration_truncate x n) (bounded_filtration_truncate y n) (fun a b => relation_le_model_relation_add_value O _ _)
    (fun a b => relation_le_model_relation_add_value O _ _)
  have h_le_3226 : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h_le_3226 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.prime_weight_bound_of_uniform_estimate n) (y.prime_weight_bound_of_uniform_estimate n) ≤ dist (exists_residue_specialization O ⊤ (x.prime_weight_bound_of_uniform_estimate n)) (exists_residue_specialization O ⊤ (y.prime_weight_bound_of_uniform_estimate n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := exists_residue_specialization O ⊤ (x.prime_weight_bound_of_uniform_estimate n)) (y := exists_residue_specialization O ⊤ (y.prime_weight_bound_of_uniform_estimate n))) hε.le]
  have lx : dist (exists_residue_specialization O ⊤ x) (exists_residue_specialization O ⊤ (x.prime_weight_bound_of_uniform_estimate n)) ≤ dist x (x.prime_weight_bound_of_uniform_estimate n) := by
    simpa using (lipschitz_with_one_specialization O ⊤).dist_le_mul x (x.prime_weight_bound_of_uniform_estimate n)
  have ly : dist (exists_residue_specialization O ⊤ y) (exists_residue_specialization O ⊤ (y.prime_weight_bound_of_uniform_estimate n)) ≤ dist y (y.prime_weight_bound_of_uniform_estimate n) := by
    simpa using (lipschitz_with_one_specialization O ⊤).dist_le_mul y (y.prime_weight_bound_of_uniform_estimate n)
  linarith [dist_triangle4 x (x.prime_weight_bound_of_uniform_estimate n) (y.prime_weight_bound_of_uniform_estimate n) y, dist_comm y (y.prime_weight_bound_of_uniform_estimate n),
    dist_triangle4 (exists_residue_specialization O ⊤ (x.prime_weight_bound_of_uniform_estimate n)) (exists_residue_specialization O ⊤ x) (exists_residue_specialization O ⊤ y) (exists_residue_specialization O ⊤ (y.prime_weight_bound_of_uniform_estimate n)),
    dist_comm (exists_residue_specialization O ⊤ (x.prime_weight_bound_of_uniform_estimate n)) (exists_residue_specialization O ⊤ x)]

theorem cone_midpoint_dist_bound {X Y : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] [MetricSpace Y] [MetricCone Y]
    [Had_100 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have mat_110 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (Had_100.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, Had_100.mid, Had_100.dist_interpolate_1 x y mat_110]; ring))
  have hy : dist (f (Had_100.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [Had_100.mid, Had_100.dist_segment_right_1 x y mat_110]; ring))
  have cn := Had_100.dist_midpoint_sq_le (f x) (f y) (f (Had_100.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (Had_100.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • Had_100.mid (f x) (f y) from rfl, MetricCone.dist_smul_smul_1]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end Ari_102.FilteredRingEstimates
