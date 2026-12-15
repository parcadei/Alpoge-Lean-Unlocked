module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Ari_102.IntervalIntegralPositivity
variable {n : Measure ℝ} [IsFiniteMeasure n]

theorem ae_nonneg_of_interval_integrals {g : ℝ → ℝ} (hg : Integrable g n)
    (h : ∀ s t, s ≤ t → 0 ≤ ∫ x in Ioc s t, g x ∂n) :
    0 ≤ᵐ[n] g := by
  have h_loc_14752 : ∀ a b, a ≤ b → 0 ≤ ∫ x in Icc a b, g x ∂n := by
    intro a b hab
    have hk (k : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := k)
    have hI : (⋂ k : ℕ, Ioc (a - 1 / ((k : ℝ) + 1)) b) = Icc a b := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hx => ⟨le_of_not_gt fun hxa => (exists_nat_one_div_lt (sub_pos.2 hxa)).elim
        fun k hk => by linarith [(hx k).1], (hx 0).2⟩,
        fun hx k => ⟨by linarith [hx.1, hk k], hx.2⟩⟩
    have hlim := tendsto_setIntegral_of_antitone
      (s := fun k : ℕ => Ioc (a - 1 / ((k : ℝ) + 1)) b) (fun _ => measurableSet_Ioc)
      (fun i j hij => Ioc_subset_Ioc_left (by gcongr)) ⟨0, hg.integrableOn⟩
    rw [hI] at hlim
    exact ge_of_tendsto' hlim fun k => h _ _ (by linarith [hk k])
  filter_upwards [(Besicovitch.vitaliFamily n).ae_tendsto_average hg.locallyIntegrable] with x hx
  refine ge_of_tendsto (hx.comp (Besicovitch.tendsto_filterAt n x)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, Real.closedBall_eq_Icc, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (h_loc_14752 _ _ (by linarith))

def algebraic_independent_of_adjoin_eq_top (n : Measure ℝ) [IsFiniteMeasure n] {S : Set ℝ} (hS : MeasurableSet S) : Lp ℝ 2 n :=
  indicatorConstLp 2 hS (measure_ne_top n S) 1

theorem inner_indicator_eq_set_integral {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℝ 2 n) :
    ⟪algebraic_independent_of_adjoin_eq_top n hS, g⟫_ℝ = ∫ x in S, g x ∂n :=
  L2.inner_indicatorConstLp_one hS _ g

theorem closed_cone_of_interval_indicators {C : Set (Lp ℝ 2 n)} (hc : IsClosed C) (log_height_add_le_of_finrank_le : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C)
    (aeval_smul_of_homogeneous_2 : ∀ (c : ℝ≥0), ∀ f ∈ C, (c : ℝ) • f ∈ C)
    (hI : ∀ s t, s ≤ t → algebraic_independent_of_adjoin_eq_top n (measurableSet_Ioc (a := s) (b := t)) ∈ C) {f : Lp ℝ 2 n}
    (hf : 0 ≤ᵐ[n] f) :
    f ∈ C := by
  by_contra hfC
  obtain ⟨L, u, h_loc_6968, huf⟩ := geometric_hahn_banach_closed_point
    (fun a ha b hb s t hs ht _ => log_height_add_le_of_finrank_le _ (aeval_smul_of_homogeneous_2 ⟨s, hs⟩ a ha) _ (aeval_smul_of_homogeneous_2 ⟨t, ht⟩ b hb)) hc hfC
  have hu : 0 < u := by simpa using h_loc_6968 _ (aeval_smul_of_homogeneous_2 0 _ (hI 0 0 le_rfl))
  have hle : ∀ c ∈ C, L c ≤ 0 := fun c h_loc_19548 => not_lt.1 fun hpos =>
    (h_loc_6968 _ (aeval_smul_of_homogeneous_2 ⟨u / L c, (div_pos hu hpos).le⟩ c h_loc_19548)).ne
      (by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hpos.ne')
  set g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 n)).symm L
  have h_mem_2490 : ∀ x, L x = ⟪g, x⟫_ℝ := fun x => InnerProductSpace.toDual_symm_apply.symm
  have hg : 0 ≤ᵐ[n] fun x => -g x :=
    ae_nonneg_of_interval_integrals ((Lp.memLp g).integrable one_le_two).neg fun s t hst => by
      simpa [h_mem_2490, real_inner_comm _ g, inner_indicator_eq_set_integral, integral_neg] using hle _ (hI s t hst)
  rw [h_mem_2490, L2.inner_def] at huf
  refine huf.not_ge ((integral_nonpos_of_ae ?_).trans hu.le)
  filter_upwards [hg, hf] with x h1 h2
  simp at h1 h2 ⊢
  nlinarith

def SmallRangeSequence (n : Measure ℝ) (φ : ℝ → ℝ) : Prop := MemLp φ 2 n ∧ 0 ≤ᵐ[n] φ

namespace SmallRangeSequence
variable {φ ψ : ℝ → ℝ}
omit [IsFiniteMeasure n] in
theorem smul (h : SmallRangeSequence n φ) (c : ℝ≥0) : SmallRangeSequence n fun x => c * φ x :=
  ⟨h.1.const_mul _, h.2.mono fun _ hx => mul_nonneg c.2 hx⟩
omit [IsFiniteMeasure n] in
theorem fg_adjoin_and_is_transcendence_basis (h : SmallRangeSequence n φ) (h' : SmallRangeSequence n ψ) (hle : ψ ≤ᵐ[n] φ) : SmallRangeSequence n fun x => φ x - ψ x :=
  ⟨h.1.sub h'.1, hle.mono fun _ hx => sub_nonneg.2 hx⟩
omit [IsFiniteMeasure n] in
theorem ind_100 (h : SmallRangeSequence n φ) {S : Set ℝ} (hS : MeasurableSet S) : SmallRangeSequence n (S.indicator φ) :=
  ⟨h.1.indicator hS, h.2.mono fun _ hx => indicator_apply_nonneg fun _ => hx⟩
omit [IsFiniteMeasure n] in
theorem int_101 (h : SmallRangeSequence n φ) (h' : SmallRangeSequence n ψ) : Integrable (fun x => φ x * ψ x) n :=
  h.1.integrable_mul h'.1
theorem integrable_comp_measurable (h : SmallRangeSequence n φ) : Integrable φ n := h.1.integrable one_le_two
theorem bounded_size_of_computable_majorant (hm : Measurable φ) (C : ℝ) (h : ∀ᵐ x ∂n, 0 ≤ φ x ∧ φ x ≤ C) : SmallRangeSequence n φ :=
  ⟨MemLp.of_bound hm.aestronglyMeasurable C
    (h.mono fun _ hx => (Real.norm_of_nonneg hx.1).trans_le hx.2), h.mono fun _ hx => hx.1⟩
theorem const {c : ℝ} (hc : 0 ≤ c) : SmallRangeSequence n fun _ => c := ⟨memLp_const c, ae_of_all _ fun _ => hc⟩
end SmallRangeSequence

theorem small_range_functional_estimate {lo hi δ ε : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (log_height_add_le_of_finrank_le : ∀ φ ψ χ, SmallRangeSequence n φ → SmallRangeSequence n ψ → SmallRangeSequence n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ t ∈ Icc lo hi, ∀ ψ, SmallRangeSequence n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ ε * ∫ x, ψ x ∂n)
    {ψ : ℝ → ℝ} (hψ : SmallRangeSequence n ψ) : F ψ ≤ ε * ∫ x, ψ x ∂n := by
  have key (m : ℕ) : ∀ ψ, SmallRangeSequence n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo + m * δ) →
      F ψ ≤ ε * ∫ x, ψ x ∂n := by
    induction m with
    | zero =>
      intro ψ hψ hsup
      refine hloc lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [hs, hsup] with x hx h0 eva_108
      exact ⟨by linarith [hx.1], by simpa using h0 eva_108⟩
    | succ m ih =>
      intro ψ hψ hsup
      have hS : MeasurableSet (Iic (lo + m * δ)) := measurableSet_Iic
      have h1 := ih _ (hψ.ind_100 hS) (ae_of_all _ fun x hx => (indicator_apply_ne_zero.1 hx).1)
      have h2 := hloc (min (lo + (m + 1) * δ) hi)
        ⟨le_min (le_add_of_nonneg_right (by positivity)) hlo, min_le_right _ _⟩ _
        (hψ.ind_100 hS.compl) (by
          filter_upwards [hs, hsup] with x hx h0 eva_108
          obtain ⟨hxS, eva_108⟩ := indicator_apply_ne_zero.1 eva_108
          exact ⟨by linarith [min_le_left (lo + (m + 1) * δ) hi, not_le.1 hxS],
            le_min (by simpa using h0 eva_108) hx.2⟩)
      have := log_height_add_le_of_finrank_le _ _ _ (hψ.ind_100 hS) (hψ.ind_100 hS.compl) hψ
        fun x => (indicator_self_add_compl_apply _ ψ x).symm
      simp only [integral_indicator hS, integral_indicator hS.compl] at h1 h2
      rw [← integral_add_compl hS hψ.integrable_comp_measurable]
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge ((hi - lo) / δ)
  exact key m ψ hψ (hs.mono fun x hx _ => by linarith [hx.2, (div_le_iff₀ hδ).1 hm])

theorem global_bound_of_local_subadditive {lo hi δ₀ C : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ₀) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (log_height_add_le_of_finrank_le : ∀ φ ψ χ, SmallRangeSequence n φ → SmallRangeSequence n ψ → SmallRangeSequence n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, SmallRangeSequence n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n) {ψ : ℝ → ℝ} (hψ : SmallRangeSequence n ψ) : F ψ ≤ 0 := by
  refine ge_of_tendsto (((by fun_prop : Continuous fun δ : ℝ => C * δ * ∫ x, ψ x ∂n).tendsto'
    0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun δ prime_measure_eq_3 =>
      small_range_functional_estimate hlo prime_measure_eq_3.1 hs F log_height_add_le_of_finrank_le (hloc δ prime_measure_eq_3) hψ)

end Ari_102.IntervalIntegralPositivity
