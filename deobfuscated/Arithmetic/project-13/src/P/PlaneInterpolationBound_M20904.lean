module

public import P.ExistsUniformTraceBound_M37829
public import P.IntegrableOnWeightedTail_M54542

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.ContinuousIntegration_3
universe u
open MetricCone Mri_100

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem norm_fourier_sum_sq_le (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem sum_norm_sq_le_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_norm_sq_joint (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (theta_add_two_smul x y) :=
  ((fst_mem_lp_two x y).integrable_sq.add (mem_lp_snd x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (norm_fourier_sum_sq_le p))

theorem distance_sq_projection_bound (x y : Mri_100 L) (A : ℝ≥0) :
    ∫ p, eventually_common_zero_condition A p ∂theta_add_two_smul x y ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 + dist y (y.prime_weight_bound_of_uniform_estimate A) ^ 2 := by
  have cont := continuous_common_zero_function (E := ℝ) A
  have bounded_integral_filtration := integrable_of_second_moment (integrable_squared_norm x) A
  have h_loc_20870 := integrable_of_second_moment (integrable_squared_norm y) A
  rw [uniform_estimate_sq_eq_integral, uniform_estimate_sq_eq_integral]
  rw [← map_fst_joint_measure x y] at bounded_integral_filtration ⊢
  rw [← coupling_snd_marginal x y] at h_loc_20870 ⊢
  have h_loc_2361 := bounded_integral_filtration.comp_measurable measurable_fst
  have h_loc_9532 := h_loc_20870.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_of_second_moment (integrable_norm_sq_joint x y) A) (h_loc_2361.add h_loc_9532) fun p => ?_).trans_eq
    (integral_add h_loc_2361 h_loc_9532)
  simp only [eventually_common_zero_condition, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) {x y : ∀ i, Mri_100 (L i)}

theorem ultrafilter_family_condition.eventually_tail_integral_le (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, eventually_common_zero_condition A p ∂theta_add_two_smul (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.exi_114 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (distance_sq_projection_bound _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def family_step (x : ∀ i, Mri_100 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def filtration_level_element (x : ∀ i, Mri_100 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, family_step U x b

theorem family_step_antitone (x : ∀ i, Mri_100 (L i)) : Antitone (family_step U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_filtration_level (x : ∀ i, Mri_100 (L i)) : Antitone (filtration_level_element U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem filtration_level_le_step (x : ∀ i, Mri_100 (L i)) {a b : ℝ} (h : b < a) : filtration_level_element U x a ≤ family_step U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_upper_rectangle_measure (x y : ∀ i, Mri_100 (L i)) (a b : ℝ) :
    Tendsto (fun i => (theta_add_two_smul (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (family_step U x a ⊓ family_step U y b))) := by
  simp only [measure_upper_rectangle_eq_inf, family_step, ← map_inf U.cls]
  exact U.tendsto_val_of_error_tendsto_zero _

theorem upper_rectangle_measure_eq {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : measure_convergence (fun i => theta_add_two_smul (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (filtration_level_element U x a ⊓ filtration_level_element U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have h_loc_13151 : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (family_step U x a ⊓ family_step U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (family_step U x a' ⊓ family_step U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.measure_le_of_tendsto (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_upper_rectangle_measure U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_upper_rectangle_measure U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := CompleteValuedLattice.tendsto_val_iinf (a := fun n : ℕ => family_step U x (a - 1 / (n + 1)) ⊓ family_step U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (family_step_antitone U x (h_loc_13151 a hmn)) (family_step_antitone U y (h_loc_13151 b hmn))
    rw [iInf_inf_eq, ← inf_left_eq_sequence (family_step_antitone U x), ← inf_left_eq_sequence (family_step_antitone U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (h_loc_13151 a hmn)) (Ici_subset_Ici.2 (h_loc_13151 b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (inf_left_eq_sequence (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (Con_101.val_mono (inf_le_inf (filtration_level_le_step U x h₂) (filtration_level_le_step U y h₄))).trans (step h₁ h₃).1

include U in
theorem exists_limit_finite_second_moment (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    measure_convergence (fun i => theta_add_two_smul (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.eventually_tail_integral_le hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂theta_add_two_smul (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := integral_norm_sq_le_tail (integrable_norm_sq_joint (x i) (y i)) A
    rw [pair_measure_univ] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := ultrafilter_second_moment_bound 𝒰 (fun i => theta_add_two_smul (x i) (y i)) (fun i => integrable_norm_sq_joint _ _)
    (hC.mono fun i hi => (pair_measure_univ _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integral_step_le (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_norm_sq_joint _ _) hM).1⟩

theorem complete_filtration_of_ultrafilter (hx : ultrafilter_family_condition 𝒰 x) : IsCompleteFiltration (filtration_level_element U x) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_limit_finite_second_moment U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine antitone_second_moment_bound (antitone_filtration_level U x) (iinf_interval_eq_iterated_iinf _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (filtration_level_element U x a), ← upper_rectangle_measure_eq U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, pair_measure_univ, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_scaled_residue_pairing
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_of_quadratic_growth int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (sum_norm_sq_le_norm_sq p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure represents_ultralimit (x : ∀ i, Mri_100 (L i)) (z : Mri_100 N) : Prop where
  small_range_measure_transfer : ultrafilter_family_condition 𝒰 x
  step : ∀ a, z.step a = filtration_level_element U x a

theorem exists_ultralimit_representative (hx : ultrafilter_family_condition 𝒰 x) : ∃ z, represents_ultralimit U x z := ⟨.reindex_bounded_family _ (complete_filtration_of_ultrafilter U hx), hx, fun _ => rfl⟩

variable {U} {z w : Mri_100 N}

theorem represents_ultralimit.plane_interpolation_bound (h : represents_ultralimit U x z) (h' : represents_ultralimit U x w) : z = w :=
  Mri_100.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem represents_ultralimit.tendsto_integral_along_ultrafilter (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂theta_add_two_smul (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂theta_add_two_smul z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_limit_finite_second_moment U hx.small_range_measure_transfer hy.small_range_measure_transfer
  have analytic_geometry : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [joint_measure_eq_of_upper_rectangles z w fun a b => by rw [upper_rectangle_measure_eq U hγ, hx.step, hy.step]]
  refine hγ.integral_continuous_of_tail_bound (fun i => integrable_norm_sq_joint _ _) int (hx.small_range_measure_transfer.eventually_tail_integral_le hy.small_range_measure_transfer) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (sum_norm_sq_le_norm_sq p) analytic_geometry]

end Ari_102.ContinuousIntegration_3
