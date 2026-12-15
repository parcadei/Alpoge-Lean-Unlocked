module

public import P.InfStepLeSumStep_M77897

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem ThresholdIndexedPath.complete_filtration_of_local_constancy {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : ThresholdIndexedPath φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem backward_orbit_nonnegative_scaling (t : ℝ≥0) : ThresholdIndexedPath fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem block_add_smul_1 (x V : Mri_100 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [binary_sum_comm, binary_sum_comm x, binary_sum_comm x, smul_eq_comp t (backward_orbit_nonnegative_scaling t), smul_eq_comp s (backward_orbit_nonnegative_scaling s),
    comp_add_action _ _ _ _ (e ▸ backward_orbit_nonnegative_scaling (s + t)), smul_eq_comp (s + t) (backward_orbit_nonnegative_scaling _)]
  simp only [e]

theorem distance_le_distance_composed {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : Mri_100 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : ThresholdIndexedPath fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.finrank_span_aeval_le
    obtain ⟨C', hC'⟩ := (backward_orbit_nonnegative_scaling K).finrank_span_aeval_le
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : Mri_100 L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [binary_sum_comm z (comp φ hφ V), comp_add_action _ _ _ _ (e ▸ backward_orbit_nonnegative_scaling K), binary_sum_comm z,
      smul_eq_comp K (backward_orbit_nonnegative_scaling K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using dist_translate_scaled_sum (comp _ hρ V) _ (comp _ hρ V) _

def concatenate_intervals (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def finite_set_weight_2 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem family_bound_mono : Monotone (concatenate_intervals s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem bounded_triangle_function_estimate (a : ℝ) : |concatenate_intervals s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem concatenation_backward_orbit : ThresholdIndexedPath (concatenate_intervals s ρ) := .complete_filtration_of_local_constancy (family_bound_mono s ρ) (bounded_triangle_function_estimate s ρ)

theorem concatenate_intervals_gap {g a : ℝ} (hg : g ∈ s) (h : a < g) : concatenate_intervals s ρ a + ρ ≤ concatenate_intervals s ρ g := by
  classical
  rw [concatenate_intervals, concatenate_intervals, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := family_bound_mono (s.erase g) ρ h.le
  simp only [concatenate_intervals] at this
  linarith

theorem abs_finite_set_weight_le (n : ℕ) (a : ℝ) : |finite_set_weight_2 s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem finite_weight_backward_orbit (n : ℕ) : ThresholdIndexedPath (finite_set_weight_2 s ρ n) :=
  .complete_filtration_of_local_constancy (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (abs_finite_set_weight_le s ρ n)

theorem monotone_linear_sub_weight (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - finite_set_weight_2 s ρ n a := by
  intro a b h
  have real_scale : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : finite_set_weight_2 s ρ n b - finite_set_weight_2 s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [finite_set_weight_2, finite_set_weight_2, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((real_scale _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem finite_weight_tends_to_concatenation (a : ℝ) : Tendsto (fun n => finite_set_weight_2 s ρ n a) atTop (𝓝 (concatenate_intervals s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_comp_truncation (V : Mri_100 L) :
    Tendsto (fun n => comp _ (finite_weight_backward_orbit s ρ n) V) atTop (𝓝 (comp _ (concatenation_backward_orbit s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (finite_set_weight_2 s ρ n a - concatenate_intervals s ρ a) ^ 2 ∂V.exists_computable_theta_level) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.exists_computable_theta_level)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((finite_weight_backward_orbit s ρ n).mono.measurable.sub (family_bound_mono s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [abs_finite_set_weight_le s ρ n a, bounded_triangle_function_estimate s ρ a])) 2
    · simpa using ((finite_weight_tends_to_concatenation s ρ a).sub_const (concatenate_intervals s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← dist_comp_sq_eq_integral _ _ (finite_weight_backward_orbit s ρ _) (concatenation_backward_orbit s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_const_box_add {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuous_pair_add.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem common_translation_distance_bound (V x y : Mri_100 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (concatenation_backward_orbit s ρ) V) (y ⊞₂ comp _ (concatenation_backward_orbit s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_comp_truncation s ρ V).tendsto_const_box_add x).dist ((tendsto_comp_truncation s ρ V).tendsto_const_box_add y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (distance_le_distance_composed _ (monotone_linear_sub_weight s ρ n) V x y)

theorem step_le_comp_step_1 {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (V : Mri_100 L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem comp_step_le_of_lt {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (V : Mri_100 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem reindexed_steps_comparable {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (V : Mri_100 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (step_le_comp_step_1 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => comp_step_le_of_lt hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem filtration_step_comparable {x Z : Mri_100 L} {A α β : ℝ} (hx : BoundedFiltration x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (field_tower_derivation_property_of_uniformity : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((inf_step_le_sum_step_1 x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [sum_step_eq_finset_sup]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem translated_steps_comparable {x : Mri_100 L} {A : ℝ≥0} (hx : BoundedFiltration x A) (V : Mri_100 L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (concatenation_backward_orbit s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (concatenation_backward_orbit s (2 * A)) V).step t ≤ V.step g := by
  refine filtration_step_comparable hx (α := concatenate_intervals s (2 * A) g - 2 * A) (step_le_comp_step_1 _ V g)
    (fun a ha => comp_step_le_of_lt _ V fun b hb => ?_) (by simp) t
  have := concatenate_intervals_gap s (2 * A) hg hb
  push_cast at this
  linarith
end Mri_100

end Ari_102
