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
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem bound_of_disjoint_prime_supports {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    pol_100 x y ≤ z := by
  intro c
  rw [sum_split_function, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem filtration_sum_mono {x x' y y' : Mri_100 L} (h : x ≤ x') (h' : y ≤ y') : pol_100 x y ≤ pol_100 x' y' :=
  bound_of_disjoint_prime_supports fun a b => (inf_le_inf (h a) (h' b)).trans (inf_step_le_sum_step_2 x' y' a b)

theorem filtration_sum_const_eq_translate (x : Mri_100 L) (c : ℝ) : pol_100 x (const c) = x.represents_ultralimit_scalar_action c := by
  refine le_antisymm (bound_of_disjoint_prime_supports fun a b => ?_) fun d => ?_
  · rw [shift_step, const_step]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [shift_step, const_step_eq_top] using inf_step_le_sum_step_2 x (const c) (d - c) c

theorem scaled_filtration_sum_le (x y : Mri_100 L) (c : ℝ) : pol_100 (x.represents_ultralimit_scalar_action c) y ≤ (pol_100 x y).represents_ultralimit_scalar_action c :=
  bound_of_disjoint_prime_supports fun a b => by
    rw [shift_step, shift_step]
    exact (inf_step_le_sum_step_2 x y (a - c) b).trans_eq (congrArg (pol_100 x y).step (by ring))

theorem filtration_sum_smul_left (x y : Mri_100 L) (c : ℝ) : pol_100 (x.represents_ultralimit_scalar_action c) y = (pol_100 x y).represents_ultralimit_scalar_action c := by
  refine le_antisymm (scaled_filtration_sum_le x y c) fun d => ?_
  simpa [shift_shift_1] using scaled_filtration_sum_le (x.represents_ultralimit_scalar_action c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) {a : ℝ}

theorem step_le_comp_step {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [comp_step]
  exact le_iSup₂_of_le b hb le_rfl

theorem step_comp_of_threshold {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [comp_step, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem step_comp_eq_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [comp_step, ha, x.top]

theorem step_comp_eq_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [comp_step, fun b => not_le.2 (ha b)]

theorem comp_step_inf_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (CompleteValuedLattice.inf_sup_of_directed (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem inf_step_le_comp_step {φ ψ χ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (hχ : ThresholdIndexedPath χ) (x : Mri_100 L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  comp_step_inf_le hφ x fun s hs => by
    rw [inf_comm]
    refine comp_step_inf_le hψ x fun t ht => ?_
    refine le_trans ?_ (step_le_comp_step hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem comp_id_1 (h : ThresholdIndexedPath id) (x : Mri_100 L) : comp id h x = x :=
  Mri_100.ext (funext fun a => step_comp_of_threshold h x (c := a) fun _ => Iff.rfl)

theorem weighted_scale_eq_comp (t : ℝ≥0) (h : ThresholdIndexedPath fun a => t * a) (x : Mri_100 L) : eval_weighted_homogeneous_scale t x = comp _ h x := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [unitriangular_reduction_step, const_step]
  split_ifs with ht ha
  · exact (step_comp_eq_top h x fun b => by simpa [ht] using ha).symm
  · exact (step_comp_eq_bot h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (step_comp_of_threshold h x fun b => (div_le_iff₀' ht').symm).symm

theorem prime_weight_eq_comp (A : ℝ≥0) (h : ThresholdIndexedPath fun a => max (-A) (min A a)) (x : Mri_100 L) :
    prime_weight_bound_of_uniform_estimate A x = comp _ h x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [truncated_filtration_step]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (step_comp_eq_top h x fun b => le_max_of_le_left h1).symm
  · refine (step_comp_of_threshold h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (step_comp_eq_bot h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem modular_transition_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : ThresholdIndexedPath fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : Mri_100 L) :
    modular_transition δ θ hδ x = comp _ h x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [rounded_filtration_step]
  refine (step_comp_of_threshold h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem ae_le_add_of_filtration_le {x y : Mri_100 L} {δ : ℝ} (h : x ≤ y.represents_ultralimit_scalar_action δ) :
    ∀ᵐ p ∂theta_add_two_smul x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, theta_add_two_smul x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), real_ici_prod_univ, measure_upper_rectangle_eq_inf,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, rat_norm_inv_two_le_one.le, mem_Iio.2 (by linarith)⟩

theorem integrable_fst_joint_measure (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable one_le_two

theorem integrable_snd_1 (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.2) (theta_add_two_smul x y) :=
  (mem_lp_snd x y).integrable one_le_two

theorem eq_integral_fst (x y : Mri_100 L) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.1 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← map_fst_joint_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_snd_eq (x y : Mri_100 L) : y.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.2 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← coupling_snd_marginal x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq_of_le_of_reverse_weight_le {x y : Mri_100 L} (h : x ≤ y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x = y := by
  have hle : ∀ᵐ p ∂theta_add_two_smul x y, p.1 ≤ p.2 := by
    simpa using ae_le_add_of_filtration_le (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (integrable_fst_joint_measure x y) (integrable_snd_1 x y) hle).1
    (le_antisymm (integral_mono_ae (integrable_fst_joint_measure x y) (integrable_snd_1 x y) hle)
      (by rwa [← eq_integral_fst, ← integral_snd_eq]))
  refine Mri_100.ext (funext fun a => Con_101.eq_of_le_of_val_ge (h a) ?_)
  rw [← measure_univ_prod_ici x y a, ← real_ici_prod_univ x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem projection_add_1 (x y : Mri_100 L) : (pol_100 x y).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, quadratic_error_bound_3, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst_joint_measure x y) (integrable_snd_1 x y), ← eq_integral_fst, ← integral_snd_eq]

theorem comp_level_eq_map {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : (comp φ h x).exists_computable_theta_level = x.exists_computable_theta_level.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [exists_computable_theta_level, joint_measure_comp φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), exists_computable_theta_level,
    Measure.map_map hφ measurable_fst]
  rfl

theorem integrable_of_polynomial_growth {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : Integrable φ x.exists_computable_theta_level := by
  obtain ⟨C, hC⟩ := h.finrank_span_aeval_le
  refine Integrable.mono'
    (((integrable_const 1).add ((mem_lp_two_id x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem average_eq_sum_over_fibers {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : (comp φ h x).mul_volume_ball_le_lintegral_of_circle_average = ∫ a, φ a ∂x.exists_computable_theta_level := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, comp_level_eq_map, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem composition_projection_add {φ ψ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ))
    (x : Mri_100 L) : (comp (φ + ψ) h x).mul_volume_ball_le_lintegral_of_circle_average = (comp φ hφ x).mul_volume_ball_le_lintegral_of_circle_average + (comp ψ hψ x).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [average_eq_sum_over_fibers, average_eq_sum_over_fibers, average_eq_sum_over_fibers]
  exact integral_add (integrable_of_polynomial_growth hφ x) (integrable_of_polynomial_growth hψ x)

theorem filtration_sum_comp_assoc (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (V x : Mri_100 L) :
    pol_100 (comp φ hφ V) (pol_100 (comp ψ hψ V) x) = pol_100 (comp (φ + ψ) h V) x := by
  refine (eq_of_le_of_reverse_weight_le (bound_of_disjoint_prime_supports fun a b => comp_step_inf_le h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((inf_step_le_sum_step_2 _ _ (φ s) (ψ s + b)).trans ((pol_100 _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (step_le_comp_step hφ V le_rfl))
      ((inf_le_inf_right _ (step_le_comp_step hψ V le_rfl)).trans (inf_step_le_sum_step_2 _ x (ψ s) b))
  · rw [projection_add_1, projection_add_1, projection_add_1, composition_projection_add hφ hψ, add_assoc]

theorem filtration_sum_comp_eq_comp_add (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (x : Mri_100 L) :
    pol_100 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine eq_of_le_of_reverse_weight_le (bound_of_disjoint_prime_supports fun a b => inf_step_le_comp_step hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [projection_add_1, composition_projection_add hφ hψ]

end Mri_100.IntegralBounds_1
end Ari_102
