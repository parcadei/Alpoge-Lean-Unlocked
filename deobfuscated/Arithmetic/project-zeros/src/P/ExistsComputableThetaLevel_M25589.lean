module
public import P.ValMono_M81603

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Ari_102.FiniteSumIntegration_1

structure IsLeftContinuousTail (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def integral_profile (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem integral_profile_eq_of_iff {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : integral_profile e h = a := by
  rw [integral_profile, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace IsLeftContinuousTail
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : IsLeftContinuousTail E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg_of_invariant_approximation (p : IsLeftContinuousTail E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem conditional_complexity_nonneg (p : IsLeftContinuousTail E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.nonneg_of_invariant_approximation a).trans_eq (ha a le_rfl)

theorem le_profile_iff (p : IsLeftContinuousTail E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ integral_profile e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (integral_profile e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (integral_profile e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (integral_profile e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem integral_profile_antitone (p : IsLeftContinuousTail E e) : AntitoneOn (integral_profile e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.le_profile_iff hh _).2 (le.trans ((p.le_profile_iff hh' _).1 le_rfl))

theorem integral_profile_aemeasurable (p : IsLeftContinuousTail E e) : AEMeasurable (integral_profile e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.integral_profile_antitone

theorem exists_lipschitz_remainder (p : IsLeftContinuousTail E e) : ∃ C, ∀ h ∈ Ioc 0 E, |integral_profile e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.le_profile_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : integral_profile e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.le_profile_iff hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem integrable_on_profile_mul (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    IntegrableOn (fun h => integral_profile e h * integral_profile e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.exists_lipschitz_remainder p'.exists_lipschitz_remainder
  refine Integrable.of_bound (p.integral_profile_aemeasurable.mul p'.integral_profile_aemeasurable).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem interval_integrable_mul_continuous (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    IntervalIntegrable (fun h => integral_profile e h * integral_profile e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.conditional_complexity_nonneg).2 (p.integrable_on_profile_mul p')

def exists_computable_theta_level (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (integral_profile e h, integral_profile e' h)

instance : IsFiniteMeasure (exists_computable_theta_level E e e') := by unfold exists_computable_theta_level; infer_instance
private theorem ae_measurable_integral_profile_pair (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    AEMeasurable (fun h => (integral_profile e h, integral_profile e' h)) (volume.restrict (Ioc 0 E)) :=
  p.integral_profile_aemeasurable.prodMk p'.integral_profile_aemeasurable

theorem measure_upper_rectangle_eq_min (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') (s t : ℝ) :
    (exists_computable_theta_level E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have h_loc_4613 : (fun h => (integral_profile e h, integral_profile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.le_profile_iff ⟨h0, hE⟩ s).1 hs, (p'.le_profile_iff ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.le_profile_iff ⟨h0, hE⟩ s).2 hs, (p'.le_profile_iff ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [exists_computable_theta_level, measureReal_def, Measure.map_apply_of_aemeasurable (ae_measurable_integral_profile_pair p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, h_loc_4613,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.nonneg_of_invariant_approximation s) (p'.nonneg_of_invariant_approximation t))]

theorem integrable_iff_comp_rep (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (exists_computable_theta_level E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (ae_measurable_integral_profile_pair p p')).2 (p.integrable_on_profile_mul p')

theorem level_pairing_eq_integral (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    ∫ z, z.1 * z.2 ∂exists_computable_theta_level E e e' = ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h := by
  rw [exists_computable_theta_level, integral_map (ae_measurable_integral_profile_pair p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.conditional_complexity_nonneg]

theorem integral_add_of_min_eq_add (valuation_bound_polynomial_eval : IsLeftContinuousTail E e) (pe' : IsLeftContinuousTail E e') (pf : IsLeftContinuousTail F f) (pf' : IsLeftContinuousTail F f')
    (function_subring_on : IsLeftContinuousTail G g) (h_arg_12897 : IsLeftContinuousTail G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, integral_profile g h * integral_profile g' h =
      (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h) + ∫ h in (0 : ℝ)..F, integral_profile f h * integral_profile f' h := by
  have hl : exists_computable_theta_level G g g' = exists_computable_theta_level E e e' + exists_computable_theta_level F f f' := Mri_100.measure_ext_upper_orthants fun s t => by
    rw [measureReal_add_apply, function_subring_on.measure_upper_rectangle_eq_min h_arg_12897, valuation_bound_polynomial_eval.measure_upper_rectangle_eq_min pe', pf.measure_upper_rectangle_eq_min pf', h]
  rw [← function_subring_on.level_pairing_eq_integral h_arg_12897, ← valuation_bound_polynomial_eval.level_pairing_eq_integral pe', ← pf.level_pairing_eq_integral pf', hl,
    integral_add_measure (valuation_bound_polynomial_eval.integrable_iff_comp_rep pe') (pf.integrable_iff_comp_rep pf')]

theorem integral_profile_sq_add (valuation_bound_polynomial_eval : IsLeftContinuousTail E e) (pf : IsLeftContinuousTail F f) (function_subring_on : IsLeftContinuousTail G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, integral_profile g h * integral_profile g h =
      (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h) + ∫ h in (0 : ℝ)..F, integral_profile f h * integral_profile f h :=
  integral_add_of_min_eq_add valuation_bound_polynomial_eval valuation_bound_polynomial_eval pf pf function_subring_on function_subring_on fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (function_subring_on.anti st), min_eq_right (valuation_bound_polynomial_eval.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (function_subring_on.anti st), min_eq_left (valuation_bound_polynomial_eval.anti st), min_eq_left (pf.anti st), h]

theorem tail_of_integral_sq_zero (p : IsLeftContinuousTail E e) (h : ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.conditional_complexity_nonneg,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.integrable_on_profile_mul p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, integral_profile e x = 0 := fun c d hc hcd hd => by
    by_contra! eva_108
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, eva_108 x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra eva_108
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.nonneg_of_invariant_approximation t).lt_of_ne' eva_108) (p.le t)
    linarith [(p.le_profile_iff ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra eva_108
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.nonneg_of_invariant_approximation t) ((p.le t).lt_of_ne eva_108) le_rfl
    linarith [not_le.1 ((p.le_profile_iff ⟨(p.nonneg_of_invariant_approximation t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem integral_sq_sub_eq (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * integral_profile e h - integral_profile e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h) +
      (∫ h in (0 : ℝ)..E, integral_profile e' h * integral_profile e' h) - 2 * c * ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h := by
  have hq : (fun h => (c * integral_profile e h - integral_profile e' h) ^ 2) = fun h =>
      c ^ 2 * (integral_profile e h * integral_profile e h) + integral_profile e' h * integral_profile e' h - 2 * c * (integral_profile e h * integral_profile e' h) := by
    funext h
    ring
  have ist_101 := (p.interval_integrable_mul_continuous p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (ist_101.add (p'.interval_integrable_mul_continuous p'))
    ((p.interval_integrable_mul_continuous p').const_mul _), intervalIntegral.integral_add ist_101 (p'.interval_integrable_mul_continuous p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem integral_profile_cauchy_schwarz (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h) * ∫ h in (0 : ℝ)..E, integral_profile e' h * integral_profile e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h) (c := ∫ h in (0 : ℝ)..E, integral_profile e' h * integral_profile e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.conditional_complexity_nonneg
        fun h _ => sq_nonneg (c * integral_profile e h - integral_profile e' h)
      rw [p.integral_sq_sub_eq p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end IsLeftContinuousTail
end Ari_102.FiniteSumIntegration_1
