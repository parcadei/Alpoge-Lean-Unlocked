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
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem sum_norm_sq_le_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem integrable_norm_sq_joint (x y : Mri_100 L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (theta_add_two_smul x y) := by
  exact ((fst_mem_lp_two x y).integrable_sq.add (mem_lp_snd x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using norm_fourier_sum_sq_le p)

theorem distance_sq_projection_bound (x y : Mri_100 L) (A : ℝ≥0) :
    ∫ p, eventually_common_zero_condition A p ∂theta_add_two_smul x y ≤ dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 + dist y (y.prime_weight_bound_of_uniform_estimate A) ^ 2 := by
  have key (p : ℝ × ℝ) : eventually_common_zero_condition (A : ℝ) p ≤ eventually_common_zero_condition (A : ℝ) p.1 + eventually_common_zero_condition (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [eventually_common_zero_condition, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => eventually_common_zero_condition (A : ℝ) p.1) (theta_add_two_smul x y) :=
    ((map_fst_joint_measure x y).symm ▸ integrable_of_second_moment (integrable_squared_norm x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have dot_product_singleton_words : Integrable (fun p : ℝ × ℝ => eventually_common_zero_condition (A : ℝ) p.2) (theta_add_two_smul x y) :=
    ((coupling_snd_marginal x y).symm ▸ integrable_of_second_moment (integrable_squared_norm y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [uniform_estimate_sq_eq_integral, uniform_estimate_sq_eq_integral, ← map_fst_joint_measure x y, ← coupling_snd_marginal x y,
    integral_map measurable_fst.aemeasurable (continuous_common_zero_function _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (continuous_common_zero_function _).aestronglyMeasurable,
    ← integral_add m1 dot_product_singleton_words]
  exact integral_mono (integrable_of_second_moment (integrable_norm_sq_joint x y) _) (m1.add dot_product_singleton_words) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N) {x y : ∀ i, Mri_100 (L i)}

theorem ultrafilter_family_condition.eventually_tail_integral_le (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, eventually_common_zero_condition A p ∂theta_add_two_smul (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.exi_114 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (distance_sq_projection_bound _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def family_step (x : ∀ i, Mri_100 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def filtration_level_element (x : ∀ i, Mri_100 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, family_step U x b

theorem family_step_antitone (x : ∀ i, Mri_100 (L i)) : Antitone (family_step U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_filtration_level (x : ∀ i, Mri_100 (L i)) : Antitone (filtration_level_element U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem filtration_level_le_step (x : ∀ i, Mri_100 (L i)) {a b : ℝ} (h : b < a) :
    filtration_level_element U x a ≤ family_step U x b :=
  biInf_le _ h

theorem tendsto_upper_rectangle_measure (x y : ∀ i, Mri_100 (L i)) (a b : ℝ) :
    Tendsto (fun i => (theta_add_two_smul (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (family_step U x a ⊓ family_step U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = family_step U x a ⊓ family_step U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [measure_upper_rectangle_eq_inf, e] using U.tendsto_val_of_error_tendsto_zero fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, CompleteValuedLattice (L i)] in
private theorem iinter_prod_ici_sub_reciprocal (a b : ℝ) :
    ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
  ext p
  simp only [mem_iInter, mem_prod, mem_Ici]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h n => ?_⟩
  iterate 2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [(h n).1, (h n).2]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
    constructor <;> linarith [h.1, h.2]

theorem upper_rectangle_measure_eq {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : measure_convergence (fun i => theta_add_two_smul (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (filtration_level_element U x a ⊓ filtration_level_element U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have h_loc_10673 : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (family_step U x c ⊓ family_step U y d) :=
    fun c d hc hd => (h.measure_le_of_tendsto (closed a b) (h_loc_10673 c d) (sub hc hd)).2 _ _
      (tendsto_upper_rectangle_measure U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (filtration_level_element U x a ⊓ filtration_level_element U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (val_mono (inf_le_inf (filtration_level_le_step U x h2) (filtration_level_le_step U y h4))).trans
      (((h.measure_le_of_tendsto (closed _ _) (h_loc_10673 c d) (sub h1 h3)).1 _
        (tendsto_upper_rectangle_measure U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      family_step U x (a - 1 / ((n : ℝ) + 1)) ⊓ family_step U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (family_step_antitone U x (by gcongr)) (family_step_antitone U y (by gcongr))
  have e : (⨅ n : ℕ, family_step U x (a - 1 / ((n : ℝ) + 1)) ⊓ family_step U y (b - 1 / ((n : ℝ) + 1))) =
      filtration_level_element U x a ⊓ filtration_level_element U y b := by
    simp only [filtration_level_element, inf_left_eq_sequence (family_step_antitone U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ CompleteValuedLattice.tendsto_val_iinf anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (iinter_prod_ici_sub_reciprocal a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem exists_limit_finite_second_moment (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    measure_convergence (fun i => theta_add_two_smul (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := ultrafilter_family_condition.eventually_tail_integral_le hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂theta_add_two_smul (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i h_loc_17455 h_le_8091
    refine (integral_norm_sq_le_tail (integrable_norm_sq_joint _ _) A).trans ?_
    rw [pair_measure_univ]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := ultrafilter_second_moment_bound 𝒰 (fun i => theta_add_two_smul (x i) (y i))
    (fun i => integrable_norm_sq_joint _ _) (hC.mono fun i h => (pair_measure_univ _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.integral_step_le (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => integrable_norm_sq_joint _ _) hM).1⟩

theorem complete_filtration_of_ultrafilter (hx : ultrafilter_family_condition 𝒰 x) : IsCompleteFiltration (filtration_level_element U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_limit_finite_second_moment U hx hx
  have h_loc_18941 : γ.real univ = paired_integrals_eq_diagonal N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.tendsto_scaled_residue_pairing.congr fun _ => (pair_measure_univ _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine antitone_second_moment_bound (μ := γ.map fun p => min p.1 p.2) (antitone_filtration_level U x)
    (fun a => iinf_interval_eq_iterated_iinf (family_step U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (filtration_level_element U x a),
      ← upper_rectangle_measure_eq U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, h_loc_18941]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure represents_ultralimit (x : ∀ i, Mri_100 (L i)) (z : Mri_100 N) : Prop where
  small_range_measure_transfer : ultrafilter_family_condition 𝒰 x
  step : ∀ a, z.step a = filtration_level_element U x a

theorem exists_ultralimit_representative (hx : ultrafilter_family_condition 𝒰 x) : ∃ z, represents_ultralimit U x z :=
  ⟨Mri_100.reindex_bounded_family (filtration_level_element U x) (complete_filtration_of_ultrafilter U hx), hx, fun _ => rfl⟩

variable {U} {z w : Mri_100 N}

theorem represents_ultralimit.plane_interpolation_bound (h : represents_ultralimit U x z) (h' : represents_ultralimit U x w) : z = w :=
  Mri_100.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem represents_ultralimit.tendsto_integral_along_ultrafilter (hx : represents_ultralimit U x z) (hy : represents_ultralimit U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂theta_add_two_smul (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂theta_add_two_smul z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := exists_limit_finite_second_moment U hx.small_range_measure_transfer hy.small_range_measure_transfer
  have e : theta_add_two_smul z w = γ := joint_measure_eq_of_upper_rectangles z w fun a b => by
    rw [upper_rectangle_measure_eq U hw, hx.step, hy.step]
  have analytic_geometry : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (sum_norm_sq_le_norm_sq p) analytic_geometry]
  rw [e]
  exact hw.integral_continuous_of_tail_bound (fun _ => integrable_norm_sq_joint _ _) hint
    (fun ε hε => ultrafilter_family_condition.eventually_tail_integral_le hx.small_range_measure_transfer hy.small_range_measure_transfer ε hε) hf hK

end Ari_102.ContinuousIntegration_3
