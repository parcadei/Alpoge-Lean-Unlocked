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
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg_of_invariant_approximation (p : IsLeftContinuousTail E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem conditional_complexity_nonneg (p : IsLeftContinuousTail E e) : 0 ≤ E := (p.nonneg_of_invariant_approximation 0).trans (p.le 0)

theorem le_profile_iff (p : IsLeftContinuousTail E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ integral_profile e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, mab_100⟩ := p.left (integral_profile e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (integral_profile e h) hε)
  exact (le_of_le_of_eq hs (mab_100 s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem integral_profile_antitone (p : IsLeftContinuousTail E e) : AntitoneOn (integral_profile e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.le_profile_iff h₁ _).2 (le.trans ((p.le_profile_iff h₂ _).1 le_rfl))

theorem integral_profile_aemeasurable (p : IsLeftContinuousTail E e) : AEMeasurable (integral_profile e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.integral_profile_antitone

theorem exists_lipschitz_remainder (p : IsLeftContinuousTail E e) : ∃ C, ∀ h ∈ Ioc 0 E, |integral_profile e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.le_profile_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.le_profile_iff hh b).1 le).trans_eq (hb b le_rfl))

theorem integrable_on_profile_mul (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    IntegrableOn (fun h => integral_profile e h * integral_profile e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.exists_lipschitz_remainder
  obtain ⟨C', hC'⟩ := p'.exists_lipschitz_remainder
  refine (integrable_const (C * C')).mono' (p.integral_profile_aemeasurable.mul p'.integral_profile_aemeasurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem interval_integrable_mul_continuous (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    IntervalIntegrable (fun h => integral_profile e h * integral_profile e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.conditional_complexity_nonneg).2 (p.integrable_on_profile_mul p')

def exists_computable_theta_level (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (integral_profile e h, integral_profile e' h)

instance : IsFiniteMeasure (exists_computable_theta_level E e e') := by unfold exists_computable_theta_level; infer_instance

theorem measure_upper_rectangle_eq_min (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') (s t : ℝ) :
    (exists_computable_theta_level E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have exists_hermitian_quadratic_potential : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (integral_profile e h, integral_profile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.le_profile_iff hh s).1 h₁, (p'.le_profile_iff hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.le_profile_iff hh s).2 h₁, (p'.le_profile_iff hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, exists_computable_theta_level, Measure.map_apply_of_aemeasurable (p.integral_profile_aemeasurable.prodMk p'.integral_profile_aemeasurable) exists_hermitian_quadratic_potential,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.nonneg_of_invariant_approximation s) (p'.nonneg_of_invariant_approximation t))]

theorem integrable_iff_comp_rep (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (exists_computable_theta_level E e e') :=
  (integrable_map_measure (by fun_prop) (p.integral_profile_aemeasurable.prodMk p'.integral_profile_aemeasurable)).2 (p.integrable_on_profile_mul p')

theorem level_pairing_eq_integral (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    ∫ z, z.1 * z.2 ∂exists_computable_theta_level E e e' = ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h := by
  rw [exists_computable_theta_level, integral_map (p.integral_profile_aemeasurable.prodMk p'.integral_profile_aemeasurable) (by fun_prop),
    intervalIntegral.integral_of_le p.conditional_complexity_nonneg]

theorem integral_add_of_min_eq_add (valuation_bound_polynomial_eval : IsLeftContinuousTail E e) (pe' : IsLeftContinuousTail E e') (pf : IsLeftContinuousTail F f) (pf' : IsLeftContinuousTail F f')
    (function_subring_on : IsLeftContinuousTail G g) (h_arg_12897 : IsLeftContinuousTail G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, integral_profile g h * integral_profile g' h =
      (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h) + ∫ h in (0 : ℝ)..F, integral_profile f h * integral_profile f' h := by
  have sum : exists_computable_theta_level G g g' = exists_computable_theta_level E e e' + exists_computable_theta_level F f f' := Mri_100.measure_ext_upper_orthants fun s t => by
    rw [measureReal_add_apply, function_subring_on.measure_upper_rectangle_eq_min h_arg_12897, valuation_bound_polynomial_eval.measure_upper_rectangle_eq_min pe', pf.measure_upper_rectangle_eq_min pf', h]
  rw [← function_subring_on.level_pairing_eq_integral h_arg_12897, ← valuation_bound_polynomial_eval.level_pairing_eq_integral pe', ← pf.level_pairing_eq_integral pf', sum,
    integral_add_measure (valuation_bound_polynomial_eval.integrable_iff_comp_rep pe') (pf.integrable_iff_comp_rep pf')]

theorem integral_profile_sq_add (valuation_bound_polynomial_eval : IsLeftContinuousTail E e) (pf : IsLeftContinuousTail F f) (function_subring_on : IsLeftContinuousTail G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, integral_profile g h * integral_profile g h =
      (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h) + ∫ h in (0 : ℝ)..F, integral_profile f h * integral_profile f h := by
  refine integral_add_of_min_eq_add valuation_bound_polynomial_eval valuation_bound_polynomial_eval pf pf function_subring_on function_subring_on fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (function_subring_on.anti st), min_eq_right (valuation_bound_polynomial_eval.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (function_subring_on.anti st), min_eq_left (valuation_bound_polynomial_eval.anti st), min_eq_left (pf.anti st), h]

theorem tail_of_integral_sq_zero (p : IsLeftContinuousTail E e) (h : ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.conditional_complexity_nonneg, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrable_on_profile_mul p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, integral_profile e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.nonneg_of_invariant_approximation t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.le_profile_iff ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, mab_100⟩ := p.left t
    rw [← mab_100 (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.nonneg_of_invariant_approximation _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.le_profile_iff ⟨(p.nonneg_of_invariant_approximation _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_sq_sub_eq (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * integral_profile e h - integral_profile e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h) +
      (∫ h in (0 : ℝ)..E, integral_profile e' h * integral_profile e' h) - 2 * c * ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h := by
  have i₁ := (p.interval_integrable_mul_continuous p).const_mul (c ^ 2)
  have i₂ := p'.interval_integrable_mul_continuous p'
  have i₃ := (p.interval_integrable_mul_continuous p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem integral_profile_cauchy_schwarz (p : IsLeftContinuousTail E e) (p' : IsLeftContinuousTail E e') :
    (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h) * ∫ h in (0 : ℝ)..E, integral_profile e' h * integral_profile e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, integral_profile e h * integral_profile e' h) (c := ∫ h in (0 : ℝ)..E, integral_profile e' h * integral_profile e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * integral_profile e h - integral_profile e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.conditional_complexity_nonneg fun _ _ => sq_nonneg _
      rw [p.integral_sq_sub_eq p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end IsLeftContinuousTail
end Ari_102.FiniteSumIntegration_1
