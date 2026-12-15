module

public import P.IntegrableOnPositiveRay_M80258

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100.IntegralBounds_1
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_step_le_sum_step_2 (x y : Mri_100 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (pol_100 x y).step (a + b) := by
  rw [sum_split_function]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem bound_of_disjoint_prime_supports {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : pol_100 x y ≤ z := fun c => by
  rw [sum_split_function, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem filtration_sum_mono {x x' y y' : Mri_100 L} (h : x ≤ x') (h' : y ≤ y') : pol_100 x y ≤ pol_100 x' y' :=
  bound_of_disjoint_prime_supports fun a b => (inf_le_inf (h a) (h' b)).trans (inf_step_le_sum_step_2 x' y' a b)

theorem filtration_sum_const_eq_translate (x : Mri_100 L) (c : ℝ) : pol_100 x (const c) = x.represents_ultralimit_scalar_action c := by
  refine le_antisymm (bound_of_disjoint_prime_supports fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [const_step_eq_bot_of_lt h, inf_bot_eq]; exact bot_le
  · have := inf_step_le_sum_step_2 x (const c) (a - c) c
    rwa [const_step_eq_top le_rfl, inf_top_eq, sub_add_cancel] at this

theorem scaled_filtration_sum_le (x y : Mri_100 L) (c : ℝ) : pol_100 (x.represents_ultralimit_scalar_action c) y ≤ (pol_100 x y).represents_ultralimit_scalar_action c :=
  bound_of_disjoint_prime_supports fun a b => by
    rw [shift_step, shift_step, ← sub_add_eq_add_sub]
    exact inf_step_le_sum_step_2 x y (a - c) b

theorem filtration_sum_smul_left (x y : Mri_100 L) (c : ℝ) : pol_100 (x.represents_ultralimit_scalar_action c) y = (pol_100 x y).represents_ultralimit_scalar_action c := by
  refine le_antisymm (scaled_filtration_sum_le x y c) fun a => ?_
  have := scaled_filtration_sum_le (x.represents_ultralimit_scalar_action c) y (-c) (a - c)
  rwa [shift_shift_1, add_neg_cancel, scalar_action_zero, shift_step, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) {a : ℝ}

theorem step_le_comp_step {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem step_comp_of_threshold {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (step_le_comp_step h x ((hc c).2 le_rfl))

theorem step_comp_eq_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => step_le_comp_step h x (ha b))

theorem step_comp_eq_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem comp_step_inf_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | eva_108
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CompleteValuedLattice.inf_sup_of_directed dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem comp_id_1 (h : ThresholdIndexedPath id) (x : Mri_100 L) : comp id h x = x := by
  ext a; exact step_comp_of_threshold h x fun _ => Iff.rfl

theorem weighted_scale_eq_comp (t : ℝ≥0) (h : ThresholdIndexedPath fun a => t * a) (x : Mri_100 L) : eval_weighted_homogeneous_scale t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [unitriangular_reduction_step, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [const_step_eq_top ha, step_comp_eq_top h x fun b => by simpa using ha]
    · rw [const_step_eq_bot_of_lt ha, step_comp_eq_bot h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [scaled_filtration_step_1 ht, step_comp_of_threshold h x fun b => (div_le_iff₀' pos).symm]

theorem prime_weight_eq_comp (A : ℝ≥0) (h : ThresholdIndexedPath fun a => max (-A) (min A a)) (x : Mri_100 L) : prime_weight_bound_of_uniform_estimate A x = comp _ h x := by
  ext a
  rw [truncated_filtration_step]
  split_ifs with h₁ h₂
  · rw [step_comp_eq_top h x fun b => h₁.trans (le_max_left _ _)]
  · rw [step_comp_of_threshold h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [step_comp_eq_bot h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem modular_transition_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : ThresholdIndexedPath fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : Mri_100 L) :
    modular_transition δ θ hδ x = comp _ h x := by
  ext a
  rw [rounded_filtration_step, step_comp_of_threshold h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem ae_le_add_of_filtration_le {x y : Mri_100 L} {δ : ℝ} (h : x ≤ y.represents_ultralimit_scalar_action δ) : ∀ᵐ p ∂theta_add_two_smul x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂theta_add_two_smul x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      real_ici_prod_univ, measure_upper_rectangle_eq_inf, ← shift_step, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_fst_joint_measure (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable one_le_two

theorem integrable_snd_1 (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.2) (theta_add_two_smul x y) :=
  (mem_lp_snd x y).integrable one_le_two

theorem eq_integral_fst (x y : Mri_100 L) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.1 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← map_fst_joint_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_snd_eq (x y : Mri_100 L) : y.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.2 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← coupling_snd_marginal x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq_of_le_of_reverse_weight_le {x y : Mri_100 L} (h : x ≤ y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x = y := by
  have le : ∀ᵐ p ∂theta_add_two_smul x y, p.1 ≤ p.2 := by
    simpa using ae_le_add_of_filtration_le (δ := 0) (by rwa [scalar_action_zero])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[theta_add_two_smul x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst_joint_measure x y) (integrable_snd_1 x y) le]
    refine le_antisymm (integral_mono_ae (integrable_fst_joint_measure x y) (integrable_snd_1 x y) le) ?_
    rwa [← eq_integral_fst, ← integral_snd_eq]
  have exists_bihomogeneous_coordinates : x.exists_computable_theta_level = y.exists_computable_theta_level := by
    rw [← map_fst_joint_measure x y, ← coupling_snd_marginal x y]
    exact Measure.map_congr eq
  ext a
  exact Con_101.eq_of_le_of_val_ge (h a) (by rw [← measure_ici_eq_step, ← measure_ici_eq_step, exists_bihomogeneous_coordinates])

theorem projection_add_1 (x y : Mri_100 L) : (pol_100 x y).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, quadratic_error_bound_3, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst_joint_measure x y) (integrable_snd_1 x y), ← eq_integral_fst, ← integral_snd_eq]

theorem comp_level_eq_map {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : (comp φ h x).exists_computable_theta_level = x.exists_computable_theta_level.map φ := by
  have m := h.mono.measurable
  rw [exists_computable_theta_level, joint_measure_comp, exists_computable_theta_level, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable_of_polynomial_growth {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : Integrable φ x.exists_computable_theta_level := by
  have := (mem_lp_two_id (comp φ h x)).integrable one_le_two
  rw [comp_level_eq_map] at this
  exact this.comp_measurable h.mono.measurable

theorem average_eq_sum_over_fibers {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : (comp φ h x).mul_volume_ball_le_lintegral_of_circle_average = ∫ a, φ a ∂x.exists_computable_theta_level := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, comp_level_eq_map, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem filtration_sum_comp_assoc (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (V x : Mri_100 L) :
    pol_100 (comp φ hφ V) (pol_100 (comp ψ hψ V) x) = pol_100 (comp (φ + ψ) h V) x := by
  refine (eq_of_le_of_reverse_weight_le (bound_of_disjoint_prime_supports fun u v => comp_step_inf_le h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (step_le_comp_step hφ V le_rfl) (inf_le_inf_right _ (step_le_comp_step  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (pol_100 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (inf_step_le_sum_step_2 ..)
      _ ≤ (pol_100 (comp φ hφ V) (pol_100 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := inf_step_le_sum_step_2 ..
      _ ≤ (pol_100 (comp φ hφ V) (pol_100 (comp ψ hψ V) x)).step (u + v) :=
        Mri_100.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [projection_add_1, average_eq_sum_over_fibers, Pi.add_apply]
    rw [integral_add (integrable_of_polynomial_growth hφ V) (integrable_of_polynomial_growth hψ V), add_assoc]

theorem filtration_sum_comp_eq_comp_add (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (x : Mri_100 L) :
    pol_100 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [filtration_sum_const_eq_translate, scalar_action_zero] using filtration_sum_comp_assoc φ ψ hφ hψ h x (const 0)

end Mri_100.IntegralBounds_1
end Ari_102
