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
  set d : ℝ → ℝ := fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x'
  have e : (fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x - (if a ≤ 0 then x.mul_volume_ball_le_lintegral_of_circle_average else 0)) +
      (fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (z.step a)) x' - if a ≤ 0 then x'.mul_volume_ball_le_lintegral_of_circle_average else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, action_neg h]; split_ifs <;> ring
  have hi : Integrable d := ((integrable_centered_weighted_tail z x).add (integrable_centered_weighted_tail z x')).congr e
  have he : matrix_family_bilinear_form z x + matrix_family_bilinear_form z x' = ∫ a, d a := by
    rw [integrable_and_pairing_eq_integral z x, integrable_and_pairing_eq_integral z x',
      ← integral_add (integrable_centered_weighted_tail z x) (integrable_centered_weighted_tail z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact eq_of_tendsto_left (ae_eq_of_integral_le hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => bilinear_add_nonpos_of_sum_zero h _) (by simp [h0]))
      ((tendsto_step_pairing_left z x a).add (tendsto_step_pairing_left z x' a)) tendsto_const_nhds

private theorem filtration_pairing_add_eq_integral (x x' : Mri_100 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := integrable_meet_step_sub S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (integrable_meet_step_sub S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [step_pairing_eq_integral S x, step_pairing_eq_integral S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem val_sup_steps_eq_add (h : compatible_ring_filtrations x x') (S : L) {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (step_compl_neg_of_no_atom h ha).inf_eq_bot.le)
  have := Con_101.sym_101 (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, CompleteValuedLattice.val_bot] at this
  linarith

theorem compatible_iff_val_le (h : compatible_ring_filtrations x x') (S : L) :
    filtration_pair_compatible_1 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := filtration_pairing_add_eq_integral x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [ae_singleton_measure_zero x] with a ha
    linarith [val_sup_steps_eq_add h S ha, Con_101.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold filtration_pair_compatible_1
  rw [he]
  constructor
  · intro h0 a
    have hae := ae_eq_of_integral_le hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine le_of_ae_le_left_limits (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((tendsto_inf_step_value_left S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := Con_101.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro wed_100
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (wed_100 a)))

theorem com_101 (h : compatible_ring_filtrations x x') (S : L) : filtration_pair_compatible_1 x x' S ↔
    ∀ a, x.exists_computable_theta_level {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have wed_100 := (compatible_iff_val_le h S).1 hS a
    rw [← val_sup_steps_eq_add h S ha] at wed_100
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (Con_101.strict hlt).not_ge wed_100).symm
  · intro hS
    refine ((filtration_pairing_add_eq_integral x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [ae_singleton_measure_zero x] with a ha
    rw [← val_sup_steps_eq_add h S ha, ← hS a ha, sub_self]; rfl

theorem filtration_compatible_sup_inf (h : compatible_ring_filtrations x x') {S T : L} (hS : filtration_pair_compatible_1 x x' S)
    (hT : filtration_pair_compatible_1 x x' T) : filtration_pair_compatible_1 x x' (S ⊔ T) ∧ filtration_pair_compatible_1 x x' (S ⊓ T) := by
  have h1 := pairing_sup_inf_relation x S T
  have h2 := pairing_sup_inf_relation x' S T
  have h3 := bilinear_add_nonpos_of_sum_zero h (algebraic_independent_of_adjoin_eq_top (S ⊔ T))
  have h4 := bilinear_add_nonpos_of_sum_zero h (algebraic_independent_of_adjoin_eq_top (S ⊓ T))
  unfold filtration_pair_compatible_1 at *
  constructor <;> linarith

theorem compatible_pair_lattice_closure (h : compatible_ring_filtrations x x') : filtration_pair_compatible_1 x x' ⊥ ∧ filtration_pair_compatible_1 x x' ⊤ ∧
    SupClosed {S | filtration_pair_compatible_1 x x' S} ∧ InfClosed {S | filtration_pair_compatible_1 x x' S} ∧
    Con_101.is_algebraic_of_mem_adjoin_1 {S | filtration_pair_compatible_1 x x' S} ⊆ {S | filtration_pair_compatible_1 x x' S} := by
  refine ⟨(com_101 h ⊥).2 fun a _ => by simp,
    (com_101 h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (step_compl_neg_of_no_atom h ha).sup_eq_top],
    fun S hS T hT => (filtration_compatible_sup_inf h hS hT).1, fun S hS T hT => (filtration_compatible_sup_inf h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | filtration_pair_compatible_1 x x' S}, Con_101.is_term_conditional_prod S b < ε at hS
  show matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x'| ≤ (isi_100 x + isi_100 x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (matrix_norm_nonneg x)
    have := mul_le_mul_of_nonneg_left hs (matrix_norm_nonneg x')
    obtain ⟨a1, a2⟩ := abs_le.1 (pairing_le_norm_mul_sqrt S T x)
    obtain ⟨evr_100, blm_100⟩ := abs_le.1 (pairing_le_norm_mul_sqrt S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem filtration_pair_compatible_comp (h : compatible_ring_filtrations x x') (φ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hφ' : ThresholdIndexedPath fun a => -φ (-a))
    {S : L} (hS : filtration_pair_compatible_1 x x' S) : filtration_pair_compatible_1 (Mri_100.comp φ hφ x) (Mri_100.comp _ hφ' x') S := by
  rw [compatible_iff_val_le (compatible_pair_comp h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases szp_100 : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (szp_100 b))))]
      linarith [padic_val_rat_nonneg_of_abs_le_one (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [padic_val_rat_nonneg_of_abs_le_one (S ⊓ A)]
    push Not at szp_100 hnone
    obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := szp_100
    obtain ⟨evr_100, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨exi_122, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have wed_100 := (compatible_iff_val_le h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (le_of_ae_le_left_limits (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((tendsto_inf_step_value_left S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [wed_100 c, Con_101.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [Con_101.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (le_of_ae_le_left_limits (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (tendsto_inf_step_value_left S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨evr_100, hb1⟩ (show t < -c by linarith)
        have := wed_100 (-c)
        rw [neg_neg] at this
        linarith [Con_101.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [Con_101.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [comp_step, comp_step]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end Ari_102.Mri_100.IntegrableFunctions_2
