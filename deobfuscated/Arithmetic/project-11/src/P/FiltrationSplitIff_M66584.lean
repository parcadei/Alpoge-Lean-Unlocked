module

public import P.ExistsFieldExtensionOfIntegral_M83562

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : Mri_100 L}

theorem filtration_split_iff (h : compatible_ring_filtrations x x') (z : Mri_100 L) : weighted_witt_matrix_condition x x' z ↔ matrix_family_bilinear_form z x + matrix_family_bilinear_form z x' = 0 := by
  have split : ∀ a, (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x - if a ≤ 0 then x.mul_volume_ball_le_lintegral_of_circle_average else 0) +
      (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x' - if a ≤ 0 then x'.mul_volume_ball_le_lintegral_of_circle_average else 0) =
      matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x' := fun a => by
    rw [action_neg h]
    split_ifs <;> ring
  have int : Integrable fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x' :=
    ((integrable_centered_weighted_tail z x).add (integrable_centered_weighted_tail z x')).congr (.of_forall split)
  have residue_comparison_of_bounded_steps : matrix_family_bilinear_form z x + matrix_family_bilinear_form z x' = ∫ a, (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x') := by
    rw [integrable_and_pairing_eq_integral z x, integrable_and_pairing_eq_integral z x', ← integral_add (integrable_centered_weighted_tail z x) (integrable_centered_weighted_tail z x')]
    simp only [split]
  rw [residue_comparison_of_bounded_steps]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := ae_eq_of_integral_le int (integrable_zero ..) (.of_forall fun a => bilinear_add_nonpos_of_sum_zero h _) (by simp [e])
  exact eq_of_tendsto_left ae ((tendsto_step_pairing_left z x a).add (tendsto_step_pairing_left z x' a))
    tendsto_const_nhds

private theorem filtration_pairing_add_eq_integral (x x' : Mri_100 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_meet_step_sub S x
  have is_integral_of_jet_coordinates := (integrable_meet_step_sub S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add is_integral_of_jet_coordinates).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int is_integral_of_jet_coordinates, step_pairing_eq_integral, step_pairing_eq_integral,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem val_sup_steps_eq_add (h : compatible_ring_filtrations x x') (S : L) {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← Con_101.sym_101, ← inf_inf_distrib_left, (step_compl_neg_of_no_atom h ha).inf_eq_bot, inf_bot_eq, CompleteValuedLattice.val_bot, add_zero]

theorem compatible_iff_val_le (h : compatible_ring_filtrations x x') (S : L) :
    filtration_pair_compatible_1 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := filtration_pairing_add_eq_integral x x' S
  refine ⟨fun k a => ?_, fun k => (bilinear_add_nonpos_of_sum_zero h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [ae_singleton_measure_zero x] with b hb
    rw [← val_sup_steps_eq_add h S hb]
    exact sub_nonpos.2 (val_mono (sup_le inf_le_left inf_le_left))
  have ae := ae_eq_of_integral_le int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le_of_ae_le_left_limits ?_ tendsto_const_nhds ((tendsto_inf_step_value_left S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := val_mono (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem com_101 (h : compatible_ring_filtrations x x') (S : L) : filtration_pair_compatible_1 x x' S ↔
    ∀ a, x.exists_computable_theta_level {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (bilinear_add_nonpos_of_sum_zero h _).antisymm ?_⟩
  · refine (Con_101.eq_of_le_of_val_ge (sup_le inf_le_left inf_le_left) ?_).symm
    rw [val_sup_steps_eq_add h S ha]
    exact (compatible_iff_val_le h S).1 k a
  · rw [(filtration_pairing_add_eq_integral x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_singleton_measure_zero x] with a ha
    rw [← val_sup_steps_eq_add h S ha, ← k a ha, sub_self]
    rfl

theorem filtration_compatible_sup_inf (h : compatible_ring_filtrations x x') {S T : L} (hS : filtration_pair_compatible_1 x x' S) (hT : filtration_pair_compatible_1 x x' T) :
    filtration_pair_compatible_1 x x' (S ⊔ T) ∧ filtration_pair_compatible_1 x x' (S ⊓ T) := by
  have h₁ := pairing_sup_inf_relation x S T
  have h₂ := pairing_sup_inf_relation x' S T
  have h₃ := bilinear_add_nonpos_of_sum_zero h (algebraic_independent_of_adjoin_eq_top (S ⊔ T))
  have h₄ := bilinear_add_nonpos_of_sum_zero h (algebraic_independent_of_adjoin_eq_top (S ⊓ T))
  simp only [filtration_pair_compatible_1] at *
  constructor <;> linarith

theorem compatible_pair_lattice_closure (h : compatible_ring_filtrations x x') : filtration_pair_compatible_1 x x' ⊥ ∧ filtration_pair_compatible_1 x x' ⊤ ∧
    SupClosed {S | filtration_pair_compatible_1 x x' S} ∧ InfClosed {S | filtration_pair_compatible_1 x x' S} ∧
    Con_101.is_algebraic_of_mem_adjoin_1 {S | filtration_pair_compatible_1 x x' S} ⊆ {S | filtration_pair_compatible_1 x x' S} := by
  refine ⟨by simp [filtration_pair_compatible_1, residual_bot], by simp [filtration_pair_compatible_1, pairing_top_eq, action_neg h],
    fun _ hS _ hT => (filtration_compatible_sup_inf h hS hT).1, fun _ hS _ hT => (filtration_compatible_sup_inf h hS hT).2, fun S hS => ?_⟩
  refine (is_closed_homogeneous_elimination_locus x x').closure_subset (a := algebraic_independent_of_adjoin_eq_top S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨algebraic_independent_of_adjoin_eq_top T, hT, by rwa [controlled_product_eq_sqrt, Real.sqrt_lt' hε]⟩

private theorem val_le_inf_add_inf (h : compatible_ring_filtrations x x') {S A B : L} (hS : filtration_pair_compatible_1 x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (val_mono (inf_le_inf_left S hA)) _)
  refine le_of_ae_le_left_limits (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_inf_step_value_left S x t).add_const _)
  exact ((compatible_iff_val_le h S).1 hS c).trans (add_le_add_right (val_mono (inf_le_inf_left S (hB c hc))) _)

theorem filtration_pair_compatible_comp (h : compatible_ring_filtrations x x') (φ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hφ' : ThresholdIndexedPath fun a => -φ (-a))
    {S : L} (hS : filtration_pair_compatible_1 x x' S) : filtration_pair_compatible_1 (Mri_100.comp φ hφ x) (Mri_100.comp _ hφ' x') S := by
  refine (compatible_iff_val_le (compatible_pair_comp h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (Mri_100.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (Mri_100.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (padic_val_rat_nonneg_of_abs_le_one _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (Mri_100.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (padic_val_rat_nonneg_of_abs_le_one _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact val_le_inf_add_inf h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact val_le_inf_add_inf ((binary_sum_comm _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end Ari_102.Mri_100.IntegrableFunctions_2
