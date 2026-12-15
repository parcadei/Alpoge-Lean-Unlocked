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
    (exists_eval_growth_lipschitz : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := val_mono (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold Con_101.rel
  linarith [exists_eval_growth_lipschitz a (a ⊓ b) inf_le_left]

theorem filtration_limit_comparison {f : L → L'} (hf : Monotone f)
    (exists_eval_growth_lipschitz : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → Mri_100 L} {y : α → Mri_100 L'} {x₀ : Mri_100 L} {y₀ : Mri_100 L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := rel_map_le_of_subgroup_bound x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (rel_triangle_1 (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((rel_antitone_right_1 _ (h n (a - r))).trans (rel_map_le_1 hf exists_eval_growth_lipschitz _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), rel_map_le_of_subgroup_bound (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem filtration_coordinate_difference_bound {x y : Mri_100 L} {R : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.mul_volume_ball_le_lintegral_of_circle_average - x.mul_volume_ball_le_lintegral_of_circle_average) := by
  refine (second_moment_sub_le_integral_dist hx hy).1.trans_eq ?_
  rw [integral_snd_eq x y, eq_integral_fst x y, ← integral_sub (integrable_snd_1 x y) (integrable_fst_joint_measure x y)]
  exact congrArg _ (integral_congr_ae ((joint_measure_ae_le h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem dist_truncation_le_twice_1 {x y : Mri_100 L} {R : ℝ≥0} (hy : BoundedFiltration y R) :
    dist x (x.prime_weight_bound_of_uniform_estimate R) ≤ 2 * dist x y := by
  have hl : dist (y.prime_weight_bound_of_uniform_estimate R) (x.prime_weight_bound_of_uniform_estimate R) ≤ dist y x := by simpa using (lipschitz_scaled_projection R).dist_le_mul y x
  rw [hy.truncate_normalized_eq] at hl
  linarith [dist_triangle x y (x.prime_weight_bound_of_uniform_estimate R), dist_comm x y]

theorem dist_projection_le_twice_of_le (x : Mri_100 L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.prime_weight_bound_of_uniform_estimate B) ≤ 2 * dist x (x.prime_weight_bound_of_uniform_estimate A) :=
  dist_truncation_le_twice_1 ((bounded_filtration_truncate x A).mono (by exact_mod_cast h))

theorem exists_constant_step_bounds {x : Mri_100 L} {R : ℝ} : BoundedFiltration x R ↔
    (∀ a, (const (-R) : Mri_100 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : Mri_100 L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [const_step] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [const_step_eq_top ha] using h₁ a,
      fun a ha => by simpa [const_step_eq_bot_of_lt ha] using h₂ a⟩

theorem BoundedFiltration.norm_bound_of_bounded_steps {x : Mri_100 L} {R : ℝ} (h : BoundedFiltration x R) (hR : 0 ≤ R) :
    isi_100 x ≤ R * √(paired_integrals_eq_diagonal L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (filtration_square_le (h.low (-R) le_rfl) h.high))

theorem pairing_sum_estimate {J : Type*} (s : Finset J) {V y : Mri_100 L} {z : J → Mri_100 L}
    (pos : ∀ a, ∑ j ∈ s, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) (z j) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y)
    (hm : y.mul_volume_ball_le_lintegral_of_circle_average = ∑ j ∈ s, (z j).mul_volume_ball_le_lintegral_of_circle_average) (h : matrix_family_bilinear_form V y ≤ ∑ j ∈ s, matrix_family_bilinear_form V (z j)) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y ≤ ∑ j ∈ s, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) (z j) := by
  have hint := fun w : Mri_100 L => integrable_centered_weighted_tail V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step c)) y - ∑ j ∈ s, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step c)) (z j)
  have hg : g = fun c => (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step c)) y - if c ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) -
      ∑ j ∈ s, (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step c)) (z j) - if c ≤ 0 then (z j).mul_volume_ball_le_lintegral_of_circle_average else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have pri_109 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← integrable_and_pairing_eq_integral]
    linarith
  have hcont : Continuous fun u : Mri_100 L => matrix_family_bilinear_form u y - ∑ j ∈ s, matrix_family_bilinear_form u (z j) := by
    unfold matrix_family_bilinear_form isi_100
    fun_prop
  by_contra eva_108
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendsto_step_left V a)).eventually_ne
      (sub_pos.2 (not_le.1 eva_108)).ne'
  have := measure_mono_null hcU (ae_iff.1 pri_109)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end Mri_100
end Ari_102
