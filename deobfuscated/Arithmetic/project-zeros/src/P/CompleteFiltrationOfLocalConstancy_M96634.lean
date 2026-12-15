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
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem backward_orbit_nonnegative_scaling (t : ℝ≥0) : ThresholdIndexedPath fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem comp_add_eq_smul {φ ψ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : Mri_100 L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : ThresholdIndexedPath (ψ + φ) := by rw [e]; exact backward_orbit_nonnegative_scaling K
  rw [binary_sum_comm (z ⊞₂ _), binary_sum_comm z, comp_add_action _ _ hψ hφ h, smul_eq_comp K (backward_orbit_nonnegative_scaling K),
    binary_sum_comm]
  congr

theorem block_add_smul_1 (x V : Mri_100 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [smul_eq_comp s (backward_orbit_nonnegative_scaling s), smul_eq_comp t (backward_orbit_nonnegative_scaling t)]
  exact comp_add_eq_smul _ _ (by ext; simp; ring) x V

theorem distance_le_distance_composed {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : Mri_100 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.finrank_span_aeval_le
  have hψ : ThresholdIndexedPath fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := comp_add_eq_smul (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using antitone_dist_parallel_rays (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def concatenate_intervals (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def finite_set_weight_2 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem threshold_indicator_mono {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem abs_cast_sum_mul_le {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem family_bound_mono : Monotone (concatenate_intervals s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => threshold_indicator_mono ρ hab

theorem bounded_triangle_function_estimate (a : ℝ) : |concatenate_intervals s ρ a| ≤ s.card * ρ :=
  abs_cast_sum_mul_le s ρ fun g => by split_ifs <;> simp

theorem concatenation_backward_orbit : ThresholdIndexedPath (concatenate_intervals s ρ) := ThresholdIndexedPath.complete_filtration_of_local_constancy (family_bound_mono s ρ) (bounded_triangle_function_estimate s ρ)

theorem concatenate_intervals_gap {g a : ℝ} (hg : g ∈ s) (h : a < g) : concatenate_intervals s ρ a + ρ ≤ concatenate_intervals s ρ g := by
  unfold concatenate_intervals
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => threshold_indicator_mono ρ (g := g') h.le]

private theorem clipped_ramp_difference_le {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem abs_finite_set_weight_le (n : ℕ) (a : ℝ) : |finite_set_weight_2 s ρ n a| ≤ s.card * ρ :=
  abs_cast_sum_mul_le s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem finite_weight_backward_orbit (n : ℕ) : ThresholdIndexedPath (finite_set_weight_2 s ρ n) :=
  ThresholdIndexedPath.complete_filtration_of_local_constancy (fun a b hab => by unfold finite_set_weight_2; gcongr) (abs_finite_set_weight_le s ρ n)

theorem monotone_linear_sub_weight (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - finite_set_weight_2 s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => clipped_ramp_difference_le ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [finite_set_weight_2]
  push_cast
  linarith

theorem finite_weight_tends_to_concatenation (a : ℝ) : Tendsto (fun n => finite_set_weight_2 s ρ n a) atTop (𝓝 (concatenate_intervals s ρ a)) := by
  unfold finite_set_weight_2 concatenate_intervals
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem tendsto_comp_truncation (V : Mri_100 L) :
    Tendsto (fun n => comp _ (finite_weight_backward_orbit s ρ n) V) atTop (𝓝 (comp _ (concatenation_backward_orbit s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (finite_set_weight_2 s ρ n a - concatenate_intervals s ρ a) ^ 2 ∂V.exists_computable_theta_level) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.exists_computable_theta_level)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((finite_weight_backward_orbit s ρ n).mono.measurable.sub (family_bound_mono s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (abs_finite_set_weight_le s ρ n a) (bounded_triangle_function_estimate s ρ a))) 2
    · simpa using ((finite_weight_tends_to_concatenation s ρ a).sub_const (concatenate_intervals s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← dist_comp_sq_eq_integral _ _ (finite_weight_backward_orbit s ρ n) (concatenation_backward_orbit s ρ) V, Real.sqrt_sq dist_nonneg]

theorem common_translation_distance_bound (V x y : Mri_100 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (concatenation_backward_orbit s ρ) V) (y ⊞₂ comp _ (concatenation_backward_orbit s ρ) V) := by
  have hc (z : Mri_100 L) := (continuous_pair_add.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (tendsto_comp_truncation s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (distance_le_distance_composed (finite_weight_backward_orbit s ρ n) (monotone_linear_sub_weight s ρ n) V x y)

theorem step_le_comp_step_1 {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (V : Mri_100 L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [comp_step]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem comp_step_le_of_lt {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (V : Mri_100 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [comp_step]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem reindexed_steps_comparable {φ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (V : Mri_100 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((step_le_comp_step_1 hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (comp_step_le_of_lt hφ V fun b hbg => hb b hbg.le)

theorem filtration_step_comparable {x Z : Mri_100 L} {A α β : ℝ} (hx : BoundedFiltration x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (field_tower_derivation_property_of_uniformity : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := inf_step_le_sum_step_1 x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [sum_step_eq_finset_sup]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem translated_steps_comparable {x : Mri_100 L} {A : ℝ≥0} (hx : BoundedFiltration x A) (V : Mri_100 L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (concatenation_backward_orbit s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (concatenation_backward_orbit s (2 * A)) V).step t ≤ V.step g := by
  refine filtration_step_comparable (α := concatenate_intervals s (2 * A) g - 2 * A) hx
    (step_le_comp_step_1 (concatenation_backward_orbit s (2 * A)) V g)
    (fun a ha => comp_step_le_of_lt (concatenation_backward_orbit s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := concatenate_intervals_gap s (2 * A) hg hb
  push_cast at this
  linarith
end Mri_100

end Ari_102
