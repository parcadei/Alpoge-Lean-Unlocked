module

public import P.SmulStepBounds_M47387
public import P.StepPairingEqIntegral_M95519
public import P.ConvolutionStepLe_M20347
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem rel_map_le_1 {f : L → L'} (hf : Monotone f)
    (exists_eval_growth_lipschitz : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := exists_eval_growth_lipschitz a (a ⊓ b) inf_le_left
  have h₂ := val_mono (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem filtration_limit_comparison {f : L → L'} (hf : Monotone f)
    (exists_eval_growth_lipschitz : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Mri_100 L} {y : α → Mri_100 L'} {x₀ : Mri_100 L} {y₀ : Mri_100 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := rel_triangle_1 (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := rel_map_le_1 hf exists_eval_growth_lipschitz (x₀.step a) ((x n).step (a - r))
    have h₃ := rel_monotone_left (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [rel_map_le_of_subgroup_bound x₀ (x n) a hr, rel_map_le_of_subgroup_bound (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem filtration_coordinate_difference_bound {x y : Mri_100 L} {R : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.mul_volume_ball_le_lintegral_of_circle_average - x.mul_volume_ball_le_lintegral_of_circle_average) := by
  have e : ∫ p, |p.1 - p.2| ∂theta_add_two_smul x y = y.mul_volume_ball_le_lintegral_of_circle_average - x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [eq_integral_fst x y, integral_snd_eq x y, ← integral_sub (integrable_snd_1 x y) (integrable_fst_joint_measure x y)]
    refine integral_congr_ae ((joint_measure_ae_le h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (second_moment_sub_le_integral_dist hx hy).1

theorem dist_truncation_le_twice_1 {x y : Mri_100 L} {R : ℝ≥0} (hy : BoundedFiltration y R) : dist x (x.prime_weight_bound_of_uniform_estimate R) ≤ 2 * dist x y := by
  have h₁ := (lipschitz_scaled_projection (L := L) R).dist_le_mul y x
  rw [hy.truncate_normalized_eq, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.prime_weight_bound_of_uniform_estimate R)]

theorem dist_projection_le_twice_of_le (x : Mri_100 L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.prime_weight_bound_of_uniform_estimate B) ≤ 2 * dist x (x.prime_weight_bound_of_uniform_estimate A) :=
  dist_truncation_le_twice_1 ((bounded_filtration_truncate x A).mono h)

theorem exists_constant_step_bounds {x : Mri_100 L} {R : ℝ} : BoundedFiltration x R ↔
    (∀ a, (const (-R) : Mri_100 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : Mri_100 L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [const_step] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((const_step_eq_top ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (const_step_eq_bot_of_lt ha).le)⟩

theorem BoundedFiltration.norm_bound_of_bounded_steps {x : Mri_100 L} {R : ℝ} (h : BoundedFiltration x R) (hR : 0 ≤ R) : isi_100 x ≤ R * √(paired_integrals_eq_diagonal L) := by
  refine (pow_le_pow_iff_left₀ (matrix_norm_nonneg x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt CompleteValuedLattice.paired_integrals_nonneg]
  exact filtration_square_le (h.low _ le_rfl) h.high

theorem pairing_sum_estimate {J : Type*} (s : Finset J) {V y : Mri_100 L} {z : J → Mri_100 L}
    (pos : ∀ a, ∑ j ∈ s, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) (z j) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average = ∑ j ∈ s, (z j).mul_volume_ball_le_lintegral_of_circle_average)
    (h : matrix_family_bilinear_form V y ≤ ∑ j ∈ s, matrix_family_bilinear_form V (z j)) (a : ℝ) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y ≤ ∑ j ∈ s, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) (z j) := by
  obtain ⟨modular_coordinate_reindexing, h_loc_16055⟩ : ∃ modular_coordinate_reindexing : Mri_100 L → ℝ → ℝ,
      ∀ w b, modular_coordinate_reindexing w b = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) w - if b ≤ 0 then w.mul_volume_ball_le_lintegral_of_circle_average else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) y - ∑ j ∈ s, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (modular_coordinate_reindexing w) := fun w => funext (h_loc_16055 w) ▸ integrable_centered_weighted_tail V w
  have eq : ∀ w, ∫ b, modular_coordinate_reindexing w b = matrix_family_bilinear_form V w := fun w => by simp only [h_loc_16055, ← integrable_and_pairing_eq_integral]
  have split : ε = fun b => modular_coordinate_reindexing y b - ∑ j ∈ s, modular_coordinate_reindexing (z j) b := funext fun b => by
    simp only [hε, h_loc_16055, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have bounded_integral_filtration : Integrable fun b => ∑ j ∈ s, modular_coordinate_reindexing (z j) b := integrable_finsetSum s fun j _ => int _
  have h_loc_20870 : Integrable ε := split ▸ (int y).sub bounded_integral_filtration
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) bounded_integral_filtration, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg h_loc_20870).1 zero
  have cont : ∀ w : Mri_100 L, Tendsto (fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) w) (𝓝[<] a) (𝓝 (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) w)) :=
    fun w => ((continuous_bilinear_form_1.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_step_left V a)
  have h_lt_893 : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq h_lt_893 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! eva_108
    have := measure_mono_null (s := Ioo l a) (fun b hb => eva_108 b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end Mri_100
end Ari_102
