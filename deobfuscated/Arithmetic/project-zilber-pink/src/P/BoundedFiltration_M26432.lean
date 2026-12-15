module

public import P.ResidueWeightEqSucc_M71103
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

namespace Con_101
variable {L : Type*} [Lattice L] [Con_101 L]

theorem rel_le_controlled_product (a b : L) : rel a b ≤ is_term_conditional_prod a b := by
  have := val_le_val_1 (le_sup_left : a ≤ a ⊔ b)
  simp only [rel, is_term_conditional_prod]; linarith

theorem rel_sup_le_sum_1 [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (relation_join_bound _ _ _).trans (by linarith)
end Con_101

namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

structure BoundedFiltration (x : Mri_100 L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem bounded_filtration_truncate (x : Mri_100 L) (R : ℝ≥0) : BoundedFiltration (x.prime_weight_bound_of_uniform_estimate R) R := by
  refine ⟨fun a ha => by simp [truncated_filtration_step, ha], fun a ha => ?_⟩
  have h0 : (0 : ℝ) ≤ R := R.2
  simp [truncated_filtration_step, show ¬a ≤ -(R : ℝ) by linarith, show ¬a ≤ (R : ℝ) by linarith]

theorem exists_left_step_eq {x : Mri_100 L} (hx : (range x.step).Finite) (a : ℝ) :
    ∃ b < a, x.step b = x.step a := by
  obtain ⟨m, hm⟩ := (hx.subset (image_subset_range x.step (Iio a))).exists_minimal
    (nonempty_Iio.image _)
  obtain ⟨b₀, hb₀, rfl⟩ := hm.prop
  refine ⟨b₀, hb₀, le_antisymm ?_ (x.anti hb₀.le)⟩
  rw [x.left a]
  exact le_iInf₂ fun b hb => (le_total b b₀).elim (fun h => x.anti h)
    fun h => hm.le_of_le ⟨b, hb, rfl⟩ (x.anti h)

theorem integrable_antitone_step {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (paired_integrals_eq_diagonal L - val (s a))) (Iio 0) := by
  have wed_100 : Antitone fun a => val (s a) := fun a b h => val_le_val_1 (anti h)
  have hw : Monotone fun a => paired_integrals_eq_diagonal L - val (s a) := fun a b h => sub_le_sub_left (wed_100 h) _
  constructor
  · have h1 : IntegrableOn (fun a => a * val (s a)) (Icc 0 |R|) :=
      ((wed_100.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * val (s a)) (Ioi |R|) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [high a ((le_abs_self R).trans_lt ha), CompleteValuedLattice.val_bot]) measurableSet_Ioi
    exact (h1.union h2).mono_set fun a ha => (le_or_gt a |R|).imp (fun h => ⟨ha.le, h⟩) id
  · have h1 : IntegrableOn (fun a => a * (paired_integrals_eq_diagonal L - val (s a))) (Icc (-|R|) 0) :=
      ((hw.monotoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * (paired_integrals_eq_diagonal L - val (s a))) (Iio (-|R|)) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [low a (ha.le.trans (neg_le_neg (le_abs_self R))), paired_integrals_eq_diagonal]) measurableSet_Iio
    exact (h1.union h2).mono_set fun a ha => (le_or_gt (-|R|) a).imp (fun h => ⟨h, ha.le⟩) id

theorem complete_filtration_monotone_map {x : Mri_100 L} (hx : (range x.step).Finite) {R : ℝ} (hR : BoundedFiltration x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : IsCompleteFiltration fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  obtain ⟨hp, hn⟩ := integrable_antitone_step anti low high
  refine ⟨anti, fun a => ?_, ?_, ?_, hp, hn⟩
  · obtain ⟨b, hb, e⟩ := exists_left_step_eq hx a
    exact le_antisymm (le_iInf₂ fun c hc => anti hc.le) ((iInf₂_le b hb).trans_eq (congrArg f e))
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (low _ le_rfl).ge)
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (high _ (by linarith)).le)

theorem filtration_error_le_indicator {x y : Mri_100 L} {R ε : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    exists_monic_annihilator_of_commute x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  unfold exists_monic_annihilator_of_commute
  by_cases rea_104 : r ≤ 2 * R
  · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, rea_104⟩)]
    have key : ∀ a, rel (x.step a) (y.step (a - r)) ≤ (Ioc (-R) R).indicator (fun _ => ε) a := by
      intro a
      by_cases ha : a ∈ Ioc (-R) R
      · rw [indicator_of_mem ha]
        exact (rel_antitone_right_1 _ (y.anti (by linarith))).trans (h a)
      · rw [indicator_of_notMem ha]
        rcases not_and_or.1 ha with ha | ha
        · rw [hx.low a (not_lt.1 ha), hy.low (a - r) (by linarith [not_lt.1 ha])]; simp [rel]
        · rw [hx.high a (not_le.1 ha)]; simp [rel]
    calc ∫ a, rel (x.step a) (y.step (a - r)) ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a :=
          integral_mono_of_nonneg (Eventually.of_forall fun a => rel_nonneg _ _)
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc) (Eventually.of_forall key)
      _ = 2 * R * ε := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  · rw [indicator_of_notMem (fun hm => rea_104 hm.2)]
    have : ∀ a, rel (x.step a) (y.step (a - r)) = 0 := by
      intro a
      rcases le_or_gt a R with ha | ha
      · rw [hy.low (a - r) (by linarith)]; simp [rel]
      · rw [hx.high a ha]; simp [rel]
    simp [this]

theorem filtration_comparison_nonneg (x y : Mri_100 L) (r : ℝ) : 0 ≤ exists_monic_annihilator_of_commute x y r :=
  integral_nonneg fun _ => rel_nonneg _ _

theorem dist_le_of_near_nonneg_pairing {x y : Mri_100 L} {R ε : ℝ} (hR : 0 ≤ R) (hx : BoundedFiltration x R) (hy : BoundedFiltration y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hg : ∀ r ∈ Ioi (0 : ℝ),
      exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r := by
    intro r hr
    have h1 := filtration_error_le_indicator hx hy h hr
    have h2 := filtration_error_le_indicator hy hx h' hr
    simp only [indicator_apply] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> linarith
  have hI : ∫ r in Ioi (0 : ℝ), (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r) ≤ 8 * R ^ 2 * ε := by
    calc ∫ r in Ioi (0 : ℝ), (exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y x r)
        ≤ ∫ r in Ioi (0 : ℝ), (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun r => add_nonneg (filtration_comparison_nonneg _ _ _) (filtration_comparison_nonneg _ _ _))
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc).integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg))
      _ = 8 * R ^ 2 * ε := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
            setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  rw [dist_eq_sqrt_integral]
  exact Real.sqrt_le_sqrt (by linarith)

theorem tendsto_dist_approx_zero (x : Mri_100 L) : Tendsto (fun n : ℕ => dist x (x.prime_weight_bound_of_uniform_estimate n)) atTop (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.1 ((tendsto_filtration_approx x).comp tendsto_natCast_atTop_atTop)).congr
    fun _ => dist_comm _ _

theorem finite_step_range (x : Mri_100 L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate R).step).Finite := by
  refine ((((Set.finite_Icc ⌈(-(R : ℝ) - θ) / δ⌉ ⌈((R : ℝ) - θ) / δ⌉).image
    fun k : ℤ => x.step (θ + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [truncated_filtration_step, rounded_filtration_step]
  split_ifs with h1 h2
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;>
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact Or.inl rfl

theorem exists_finite_step_approximation (x : Mri_100 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : Mri_100 L) (R : ℝ≥0), (range y.step).Finite ∧ BoundedFiltration y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_approx_zero x).eventually (gt_mem_nhds (half_pos hε))).exists
  have hm : 0 ≤ √(paired_integrals_eq_diagonal L) := Real.sqrt_nonneg _
  have hδ : 0 < ε / (2 * (√(paired_integrals_eq_diagonal L) + 1)) := by positivity
  refine ⟨(x.modular_transition _ 0 hδ).prime_weight_bound_of_uniform_estimate n, n, finite_step_range x 0 hδ n, bounded_filtration_truncate _ _, ?_⟩
  have h1 := dist_discretization_le (θ := 0) hδ x
  have h2 : dist (x.prime_weight_bound_of_uniform_estimate n) ((x.modular_transition _ 0 hδ).prime_weight_bound_of_uniform_estimate n) ≤ dist x (x.modular_transition _ 0 hδ) := by
    simpa using (lipschitz_scaled_projection (L := L) (n : ℝ≥0)).dist_le_mul x (x.modular_transition _ 0 hδ)
  have h3 : ε / (2 * (√(paired_integrals_eq_diagonal L) + 1)) * √(paired_integrals_eq_diagonal L) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [dist_triangle x (x.prime_weight_bound_of_uniform_estimate n) ((x.modular_transition _ 0 hδ).prime_weight_bound_of_uniform_estimate n)]

theorem exists_monotone_lattice_approximation {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, is_term_conditional_prod a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  set η := ε / (s.card + 1) with h_arg_14563
  have hη : 0 < η := by positivity
  have h_le_4691 : η ≤ ε := div_le_self hε.le (by linarith [(s.card.cast_nonneg : (0 : ℝ) ≤ s.card)])
  choose g h_arg_2605 hgd using fun a => dense a η hη
  let g' : L → L := fun t => if t = ⊥ then ⊥ else if t = ⊤ then ⊤ else g t
  have h_loc_8173 : g' ⊥ = ⊥ := by simp [g']
  have h_loc_20340 : g' ⊤ = ⊤ := by by_cases h : (⊤ : L) = ⊥ <;> simp [g', h]
  have hg' : ∀ t, g' t ∈ 𝒟 ∧ is_term_conditional_prod t (g' t) < η := by
    intro t; simp only [g']; split_ifs with h1 h2
    exacts [⟨bot, by simp [h1, is_term_conditional_prod, hη]⟩, ⟨top, by simp [h2, is_term_conditional_prod, hη]⟩, ⟨h_arg_2605 t, hgd t⟩]
  let f : L → L := fun a => (s.filter (· ≤ a)).sup g'
  have hmono : Monotone f := fun a b hab => Finset.sup_mono fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans hab⟩
  have ftop : f ⊤ = ⊤ :=
    eq_top_iff.2 (h_loc_20340.ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_top⟩)))
  have is_form_bot : f ⊥ = ⊥ := by
    refine (Finset.sup_eq_bot_iff _ _).2 fun t ht => ?_
    rw [le_bot_iff.1 (Finset.mem_filter.1 ht).2, h_loc_8173]
  refine ⟨f, hmono, ftop, is_form_bot, fun a => Finset.sup_induction (p := (· ∈ 𝒟)) bot sup
    fun t _ => (hg' t).1, fun a ha => ⟨?_, ?_⟩⟩
  · calc rel a (f a) ≤ rel a (g' a) :=
          rel_antitone_right_1 _ (Finset.le_sup (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ is_term_conditional_prod a (g' a) := rel_le_controlled_product _ _
      _ ≤ ε := ((hg' a).2.trans_le h_le_4691).le
  · calc rel (f a) a ≤ ∑ t ∈ s.filter (· ≤ a), rel (g' t) a := rel_sup_le_sum_1 _ _ _
      _ ≤ ∑ t ∈ s.filter (· ≤ a), η := Finset.sum_le_sum fun t ht =>
          ((rel_antitone_right_1 _ (Finset.mem_filter.1 ht).2).trans (rel_le_controlled_product _ _)).trans
            (by rw [controlled_product_with_indicator_comm]; exact (hg' t).2.le)
      _ ≤ (s.card + 1) * η := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans s.card.le_succ) hη.le
      _ = ε := by rw [h_arg_14563, mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)]

theorem dense_finite_step_filtrations {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, is_term_conditional_prod a b < ε) :
    Dense {y : Mri_100 L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  classical
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨z, R, hz, h_mem_1236, hxz⟩ := exists_finite_step_approximation x (half_pos hε)
  set ε' := ε ^ 2 / (128 * ((R : ℝ) ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have htop : ⊤ ∈ hz.toFinset := hz.mem_toFinset.2 ⟨-R, h_mem_1236.low _ le_rfl⟩
  obtain ⟨f, hf, exists_common_period_mod_ideal, fb, h_arg_12721, pairing_sub_left⟩ := exists_monotone_lattice_approximation top bot sup dense hz.toFinset htop hε'0
  let y : Mri_100 L := reindex_bounded_family _ (complete_filtration_monotone_map hz h_mem_1236 hf exists_common_period_mod_ideal fb)
  have hyR : BoundedFiltration y R := ⟨fun a ha => (congrArg f (h_mem_1236.low a ha)).trans exists_common_period_mod_ideal,
    fun a ha => (congrArg f (h_mem_1236.high a ha)).trans fb⟩
  have mab_100 : ∀ a, rel (z.step a) (y.step a) ≤ ε' ∧ rel (y.step a) (z.step a) ≤ ε' :=
    fun a => pairing_sub_left _ (hz.mem_toFinset.2 ⟨a, rfl⟩)
  have hzy := dist_le_of_near_nonneg_pairing R.2 h_mem_1236 hyR (fun a => (mab_100 a).1) (fun a => (mab_100 a).2)
  have hs : √(16 * (R : ℝ) ^ 2 * ε') < ε / 2 := by
    rw [Real.sqrt_lt' (half_pos hε), hε', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ε), sq_pos_of_pos hε]
  refine ⟨y, ?_, ?_, fun a => h_arg_12721 _⟩
  · rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle x z y, hzy.trans_lt hs]
  · exact (hz.image f).subset (range_subset_iff.2 fun a => ⟨z.step a, ⟨a, rfl⟩, rfl⟩)

theorem sum_step_mem_inf_sup_closure (x y : Mri_100 L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  rw [sum_step_eq_finset_sup]
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, sInf_image⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, sSup_range⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self a) (mem_range_self _)

theorem finite_step_range_add {x y : Mri_100 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  (((hx.image2 _ hy).powerset.image _).powerset.image _).subset
    (range_subset_iff.2 (sum_step_mem_inf_sup_closure x y))

theorem finite_step_filtration_closure {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : Mri_100 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have hI : (image2 (· ⊓ ·) (range x.step) (range y.step)).Finite := hx.image2 _ hy
  have h_subset_105 : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simpa [sInf_pair] using inf {x.step a, y.step b} ((finite_singleton _).insert _)
      (by rintro _ (rfl | rfl); exacts [hx' a, hy' b])
  obtain ⟨T, hT, e⟩ := sum_step_mem_inf_sup_closure x y c
  rw [← e]
  refine inf T ((hI.powerset.image _).subset hT) fun t ht => ?_
  obtain ⟨S, hS, rfl⟩ := hT ht
  exact sup S (hI.subset hS) (hS.trans h_subset_105)

end Mri_100

end Ari_102
