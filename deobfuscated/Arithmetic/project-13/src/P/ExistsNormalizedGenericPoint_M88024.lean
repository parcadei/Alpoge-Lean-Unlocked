module

public import P.RelNeTopOfGenericFiberwise_M93406

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixIntegration
open int_102 int_102.Sub Closed_1
variable {T : Closed_1} {n : T.toint_102.Sub Unit}

theorem integrable_on_of_antitone_tail_zero {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toint_102.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.exists_uniform_valuation_bound_of_is_algebraic (-r) B)).toReal

theorem drop_nonneg (A B : T.toint_102.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : Con_101.rel A (ShiftedValuedLattice.shift r B) = drop A.1 B.1 r := by
  have e : (ShiftedValuedLattice.shift r B).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-r) B.1 := by rw [T.matrix_family_identity, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_inf_right, ← relative_dimension_of_ge inf_le_left]
  exact (chart_density_sub A.2 (A ⊓ ShiftedValuedLattice.shift r B).2).symm

theorem chain_eq_of_comparable_steps (x x' : T.toCommensurableSublatticeFamily.X) (r : ℝ) : ProjectiveKobayashiChain.exists_monic_annihilator_of_commute x x' r = drop x.pt.1 x'.pt.1 r := rel_shift_eq_drop _ _ r

theorem fiber_of_bijective_sections : (ShiftedValuedLattice.base : T.L Unit).1 = T.o := int_102.Sub.pow_unit_1 T.o

variable {A A' B B' : T.toint_102.Sub Unit}

theorem drop_zero_1 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, zero_stage_eq_self (T.matrix_card_le _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (rel_ne_top_of_generic_fiberwise (T.matrix_card_le _ hA) (transform_mem_of_mem (-r) hB))
    (T.rel_antitone_right_1 A (span_power_bound_antitone_1 (neg_le_neg h) (T.matrix_card_le _ hB)))

theorem drop_eq_zero_of_bounds (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-a) T.o) (h' : T.exists_uniform_valuation_bound_of_is_algebraic b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.matrix_card_le _ (origin_mem_lattice (T := T))
  have : A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-r) B :=
    calc A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-r + b) T.o := h.trans (span_power_bound_antitone_1 (by linarith) ho)
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-r) B := by
        rw [matrix_pow_prod_add_single _ _ ho]
        exact (transform_le_transform_iff _ (T.iterate_mem_ratio_closure _ _ ho) (T.matrix_card_le _ hB)).2 h'
  rw [drop, T.ree_100 this, ENNReal.toReal_zero]

def exi_109 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ n) (h' : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) : T.toCommensurableSublatticeFamily.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.matrix_family_identity (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((zero_stage_eq_self (T.matrix_card_le _ hn)).ge.trans (span_power_bound_antitone_1 (neg_nonpos.2 hs) (T.matrix_card_le _ hn))).trans this.le
  integrable_point_shift_base := by
    simp only [rel_shift_eq_drop, fiber_of_bijective_sections]
    exact integrable_on_of_antitone_tail_zero (antitone_drop hn origin_mem_lattice) (a := φ + 0) fun r =>
      drop_eq_zero_of_bounds origin_mem_lattice h' (zero_stage_eq_self (T.matrix_card_le _ origin_mem_lattice)).le
  integrable_base_shift_point := by
    simp only [rel_shift_eq_drop, fiber_of_bijective_sections]
    refine integrable_on_of_antitone_tail_zero (antitone_drop origin_mem_lattice hn) (a := 0 + φ) fun r => drop_eq_zero_of_bounds hn ?_ h
    rw [neg_zero, zero_stage_eq_self (T.matrix_card_le _ origin_mem_lattice)]

theorem rel_to_real_le_dist (x x' : T.toCommensurableSublatticeFamily.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.rel_self, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := ProjectiveKobayashiChain.torsion_lattice_criterion x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, chain_eq_of_comparable_steps, drop_zero_1 x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem galois_family_estimate (x x' : T.toCommensurableSublatticeFamily.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [ProjectiveKobayashiChain.dist_eq_sqrt_integral, chain_eq_of_comparable_steps]

theorem constant_radius_family_estimate (x x' : T.toCommensurableSublatticeFamily.X) {φ : ℝ} (h₁ : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o)
    (h₁' : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := nonneg_of_shift_le_neg_shift (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← drop_zero_1 x'.pt.2, ← drop_zero_1 x.pt.2]
        exact add_le_add (antitone_drop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitone_drop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have h_le_2091 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), drop_eq_zero_of_bounds x'.pt.2 h₂ h₁' h_le_2091,
          drop_eq_zero_of_bounds x.pt.2 h₂' h₁         h_le_2091, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [galois_family_estimate, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toCommensurableSublatticeFamily.X) (φ : ℕ) : T.toCommensurableSublatticeFamily.X :=
  exi_109 (n := x.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (transform_mem_of_mem _ origin_mem_lattice)) (transform_mem_of_mem _ origin_mem_lattice)) le_sup_right
    (sup_le inf_le_right (span_power_bound_antitone_1 (neg_le_self φ.cast_nonneg) (T.matrix_card_le _ origin_mem_lattice)))

theorem trunc_point_eq_inf_sup (x : T.toCommensurableSublatticeFamily.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := rfl

theorem tendsto_trunc_rel_sum_zero (x : T.toCommensurableSublatticeFamily.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, int_102.Sub.pow_unit_1, trunc_point_eq_inf_sup]
  rw [add_comm, T.rel_sup_left_of_le inf_le_left]
  exact add_le_add ((T.rel_antitone_right_1 _ le_sup_left).trans_eq (T.rel_inf_right _ _)) le_rfl

theorem truncation_drop_sum_le (x : T.toCommensurableSublatticeFamily.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.matrix_card_le _ (origin_mem_lattice (T := T))
  have hx := T.matrix_card_le _ x.pt.2
  have hxr : x.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-r) x.pt.1 := (zero_stage_eq_self hx).ge.trans (span_power_bound_antitone_1 (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (rel_ne_top_of_generic_fiberwise ho (transform_mem_of_mem _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (rel_ne_top_of_generic_fiberwise hx (transform_mem_of_mem _ origin_mem_lattice)) ?_)
  · rw [trunc_point_eq_inf_sup, T.rel_sup_left_of_le (inf_le_left.trans hxr)]
    exact T.rel_monotone_left (T.ackermann_iterate_bound _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_inf_right x.pt.1 (T.exists_uniform_valuation_bound_of_is_algebraic (-r) T.o)]
    refine T.rel_antitone_right_1 _ ?_
    rw [trunc_point_eq_inf_sup, transform_sup _ ((T.C _).inf_mem hx (T.iterate_mem_ratio_closure _ _ ho)) (T.iterate_mem_ratio_closure _ _ ho), shift_inf _ hx (T.iterate_mem_ratio_closure _ _ ho),
      ← matrix_pow_prod_add_single _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (span_power_bound_antitone_1 (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendsto_trunc_1 (x : T.toCommensurableSublatticeFamily.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.integrable_point_shift_base
    have h₂ := x.integrable_base_shift_point
    simp only [rel_shift_eq_drop, fiber_of_bijective_sections] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitone_drop (trunc x φ).pt.2 x.pt.2).add (antitone_drop x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have house_zero_2 : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_trunc_rel_sum_zero x)).congr fun φ => ?_
    rw [drop_zero_1 x.pt.2, drop_zero_1 (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (rel_ne_top_of_generic_fiberwise (T.matrix_card_le _ (trunc x φ).pt.2) x.pt.2) (rel_ne_top_of_generic_fiberwise (T.matrix_card_le _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact truncation_drop_sum_le x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) house_zero_2))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [galois_family_estimate, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end Ari_102.FiniteMatrixIntegration
