module
public import P.SmallRangeSequence_M29132
public import P.WeightedSequenceRelations_M40987
import P.AbsLogSubLogAddLeLogTwo_M79102
import P.EventuallyTwoLeOfLogLimit_M86937
import P.ExistsMultipleOfEigenvalueMem_M48689

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition number_field_zeta_condition.UltrafilterScale number_field_zeta_condition.ZetaLogBounds PrimeSupport_2 UniqueFactorizationMonoid

private theorem exists_ordered_coprime_sum {ε : ℝ} (hε : 0 < ε) (h : ∀ K : ℝ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧
    a + b = c ∧ Nat.Coprime a b ∧ K * (radical (a * b * c) : ℕ) ^ (1 + ε) < (c : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ a b c : ℕ, (0 < a ∧ a < b) ∧ a + b = c ∧ Nat.Coprime a b ∧ k < c ∧
      (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
  obtain ⟨a, b, c, ha, hb, habc, hcop, hlt⟩ := h k
  have h1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have ten_101 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow h1 (by linarith)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_cont_126 : k < c := by exact_mod_cast (show (k : ℝ) < c by nlinarith)
  have hle : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤
      k * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k))
  have exh_100 : (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, b, c, ⟨ha, hab⟩, habc, hcop, h_cont_126, exh_100⟩
  · rw [Nat.coprime_self] at hcop
    omega
  · exact ⟨b, a, c, ⟨hb, hab⟩, by omega, hcop.symm, h_cont_126, by rwa [mul_comm b a]⟩

theorem exists_half_plane_bounded_factor (h : ¬ radical_bound_condition) : ∃ (R : UltrafilterScale) (δ : ℝ) (a b c : ℕ → ℕ), 0 < δ ∧ CoprimeTripleSequence R δ a b c := by
  rw [radical_bound_condition] at h
  push Not at h
  obtain ⟨ε, hε, hK⟩ := h
  choose a b c hab log_height_add_le_of_finrank_le hcop hk exh_100 using fun i : ℕ => exists_ordered_coprime_sum hε hK (k := i + 2) (by omega)
  refine ⟨⟨hyperfilter ℕ, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le,
    fun i => 2 * Real.log (c i), ?_, 0⟩, ε / (1 + ε), a, b, c, div_pos hε (by linarith),
    ⟨hab, log_height_add_le_of_finrank_le, hcop, fun i => rfl, fun i => ?_⟩⟩
  · refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)).const_mul_atTop
      two_pos
    exact tendsto_atTop_mono (fun i => (by have := hk i; omega : i ≤ c i)) tendsto_id
  · have hc : (1 : ℝ) < c i := by exact_mod_cast (by have := hk i; omega : 1 < c i)
    have hl := exh_100 i
    rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp; ring, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by linarith)]
    linarith

private theorem tendsto_vanishing_bound_and_bounds {R : UltrafilterScale} {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ i, f i / R.J i ∈ Set.Icc lo hi) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 f)) ∧ R.hom_100 f ∈ Set.Icc lo hi := by
  obtain ⟨x, hx, hU⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => f i / R.J i)
    (by rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact Filter.univ_mem' h)
  have hT : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 x) := hU
  have e : R.hom_100 f = x := hT.limUnder_eq
  exact ⟨e ▸ hT, e ▸ hx⟩

private theorem sum_positive_support_eq_sum {ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ f, 0 ≤ d f) (g : ι → ℝ)
    [Fintype {f // 0 < d f}] : ∑ f : {f // 0 < d f}, d f * g f = ∑ f, d f * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => 0 < d f) (by simp) (fun f => d f * g f),
    Finset.sum_filter_of_ne]
  exact fun f _ hf => lt_of_le_of_ne (hd f) fun e => hf (by rw [← e, zero_mul])

namespace CoprimeTripleSequence
variable {R : UltrafilterScale} {δ : ℝ} {a b c : ℕ → ℕ} (h : CoprimeTripleSequence R δ a b c)
include h

private theorem pow_mul_mem_of_span_mul_le (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have := h.pos i
  have := h.add i
  fin_cases v <;> simp <;> omega

private theorem coprime_outer_terms (i : ℕ) : Nat.Coprime (a i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_self_add_right.2 (h.eventually_distance_bound_of_rationality i)

private theorem coprime_components (i : ℕ) : Nat.Coprime (b i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_add_self_right.2 (h.eventually_distance_bound_of_rationality i).symm

private theorem pairwise_coprime_triple (i : ℕ) :
    Pairwise fun v v' : Fin 3 => Nat.Coprime (![a, b, c] v i) (![a, b, c] v' i) := by
  have := h.eventually_distance_bound_of_rationality i
  have := coprime_outer_terms h i
  have := coprime_components h i
  intro v v' wed_100
  fin_cases v <;> fin_cases v' <;> simp at wed_100 ⊢ <;>
    first | assumption | exact Nat.Coprime.symm (by assumption)

private theorem log_coefficient_eq_half (i : ℕ) : Real.log (c i) = 1 / 2 * R.J i := by
  rw [h.scale]; ring

private theorem scale_j_pos (i : ℕ) : 0 < R.J i := by
  have := h.pos i
  have := h.add i
  rw [h.scale]
  exact mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < c i)))

private theorem map_of_real_matrix_exp : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c) :=
  ⟨1 / 2, Eventually.of_forall fun i => by
    have := (h.pow_mul_mem_of_span_mul_le 2 i).1
    simp only [Matrix.cons_val] at this
    rw [← h.log_coefficient_eq_half, Real.exp_log (by exact_mod_cast this)]
    simp⟩

private theorem integrality_of_power_relations {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (i : ℕ) :
    Real.log (u i) / R.J i ∈ Set.Icc 0 (1 / 2) := by
  have blo_104 := h.scale_j_pos i
  have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  refine ⟨div_nonneg (Real.log_nonneg h1) blo_104.le, (div_le_iff₀ blo_104).2 ?_⟩
  calc Real.log (u i) ≤ Real.log (c i) := Real.log_le_log (by linarith) (by exact_mod_cast (hu i).2)
    _ = 1 / 2 * R.J i := h.log_coefficient_eq_half i

theorem finite_valuation_depth_eq {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations u) ∧ 0 ≤ (PadicComplexValuation.fin u).depth R ∧
    (PadicComplexValuation.fin u).depth R ≤ 1 / 2 ∧ R.hom_100 (fun i => Real.log (max 1 |(algebraic_relation_of_cofinite_specializations u i : ℝ)|)) = (PadicComplexValuation.fin u).depth R := by
  obtain ⟨-, h0, h1⟩ := tendsto_vanishing_bound_and_bounds (h.integrality_of_power_relations hu)
  refine ⟨finite_family_count_mono h.map_of_real_matrix_exp fun i => (hu i).2, h0, h1, ?_⟩
  refine congrArg R.hom_100 (funext fun i => ?_)
  have : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  simp [max_eq_right this, PadicComplexValuation.u]

private theorem log_ratio_tendsto_half : Tendsto (fun i => Real.log (b i) / R.J i) (R.U : Filter ℕ) (𝓝 (1 / 2)) :=
  tendsto_div_of_bounded_difference (g := fun i => Real.log (c i)) (proportional_ratio_tendsto_constant h.log_coefficient_eq_half) (Eventually.of_forall fun i => by
    have := abs_log_sub_log_add_le_log_two (h.pos i).1 (h.pos i).2
    rwa [h.add i] at this)

theorem exists_finsupp_finite_place_exponents : (PadicComplexValuation.fin b).AffineRelationSystem R ∧ (PadicComplexValuation.fin c).AffineRelationSystem R ∧ (PadicComplexValuation.fin b).depth R = 1 / 2 ∧ (PadicComplexValuation.fin c).depth R = 1 / 2 ∧
    (PadicComplexValuation.fin b).places_coprime R (.fin c) := by
  have hb := fun i => h.pow_mul_mem_of_span_mul_le 1 i
  simp only [Matrix.cons_val] at hb
  refine ⟨⟨Eventually.of_forall fun i => ?_, finite_family_count_mono h.map_of_real_matrix_exp fun i => (hb i).2,
    fun _ e => by cases e⟩, ⟨Eventually.of_forall fun i => ?_, h.map_of_real_matrix_exp, fun _ e => by cases e⟩,
    (log_ratio_tendsto_half h).limUnder_eq, (proportional_ratio_tendsto_constant h.log_coefficient_eq_half).limUnder_eq, Eventually.of_forall h.coprime_components⟩
  · have := h.pos i
    show 2 ≤ b i
    omega
  · have := h.pos i
    have := h.add i
    show 2 ≤ c i
    omega

private theorem weighted_count_fiber_bounds {r : ℕ} (hr : 1 ≤ r) (f : Fin 3 × Fin (r ^ 2 + 1)) (i : ℕ) :
    0 < weighted_sum_on_count_fibre r (![a, b, c] f.1 i) f.2 ∧ weighted_sum_on_count_fibre r (![a, b, c] f.1 i) f.2 ≤ c i :=
  ⟨count_fiber_sum_pos _,
    (Nat.le_of_dvd (h.pow_mul_mem_of_span_mul_le f.1 i).1 (fiber_weight_dvd hr (h.pow_mul_mem_of_span_mul_le f.1 i).1.ne' _)).trans (h.pow_mul_mem_of_span_mul_le f.1 i).2⟩

private theorem coprime_weighted_fibre_sums_1 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Pairwise fun f f' : Fin 3 × Fin (r ^ 2 + 1) =>
    Nat.Coprime (weighted_sum_on_count_fibre r (![a, b, c] f.1 i) f.2) (weighted_sum_on_count_fibre r (![a, b, c] f'.1 i) f'.2) := by
  rintro ⟨v, j⟩ ⟨v', j'⟩ eva_108
  by_cases wed_100 : v = v'
  · subst wed_100
    exact coprime_weighted_fibre_sums fun e => eva_108 (Prod.ext rfl e)
  · exact Nat.Coprime.coprime_dvd_right (fiber_weight_dvd hr (h.pow_mul_mem_of_span_mul_le v' i).1.ne' j')
      (Nat.Coprime.coprime_dvd_left (fiber_weight_dvd hr (h.pow_mul_mem_of_span_mul_le v i).1.ne' j) (h.pairwise_coprime_triple i wed_100))

private theorem derivation_bound_of_gauss_valuation (v : Fin 3) (i : ℕ) : Real.log (![a, b, c] v i) ≤ Real.log (c i) :=
  Real.log_le_log (by exact_mod_cast (h.pow_mul_mem_of_span_mul_le v i).1) (by exact_mod_cast (h.pow_mul_mem_of_span_mul_le v i).2)

private theorem bound_of_disjoint_prime_supports {r : ℕ} (i : ℕ) : ∑ f : Fin 3 × Fin (r ^ 2 + 1),
    Real.log (weighted_sum_on_count_fibre r (![a, b, c] f.1 i) f.2) * ex r f.2 ≤ 3 / 2 * R.J i := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun v _ => weighted_log_sum_le_log.trans (h.derivation_bound_of_gauss_valuation v i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.log_coefficient_eq_half]
  ring

private theorem log_sum_le_weighted_fibre_sum {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r) * R.J i ≤
      ∑ f : Fin 3 × Fin (r ^ 2 + 1),
        Real.log (weighted_sum_on_count_fibre r (![a, b, c] f.1 i) f.2) * ((ex r f.2 : ℝ) - 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have la := h.derivation_bound_of_gauss_valuation 0 i
  have lb := h.derivation_bound_of_gauss_valuation 1 i
  simp only [Matrix.cons_val] at la lb ⊢
  have e0 := log_le_sum_log_weights (m := a i) hr
  have e1 := log_le_sum_log_weights (m := b i) hr
  have e2 := log_le_sum_log_weights (m := c i) hr
  have h_loc_1568 := h.inv_product_pos_and_le_inv_mul_pow i
  rw [log_radical_mul_coprime (Nat.coprime_mul_iff_left.2 ⟨h.coprime_outer_terms i, h.coprime_components i⟩),
    log_radical_mul_coprime (h.eventually_distance_bound_of_rationality i)] at h_loc_1568
  have hr0 : (0 : ℝ) ≤ 2 / r := by positivity
  have := mul_le_mul_of_nonneg_left la hr0
  have := mul_le_mul_of_nonneg_left lb hr0
  have shifted_commutator_sandwich_eq_zero : (δ / 2 - 3 / (r : ℝ)) * (2 * Real.log (c i)) =
      δ * Real.log (c i) - 3 * (2 / r * Real.log (c i)) := by ring
  have mul_106 : (1 - δ) * Real.log (c i) = Real.log (c i) - δ * Real.log (c i) := by ring
  rw [mul_106] at h_loc_1568
  rw [h.scale, shifted_commutator_sandwich_eq_zero]
  linarith

theorem ramification_depth_sum_lower_bound {r₀ : ℕ} (hr : 1 ≤ r₀) : ∃ F : ThreeColorScaleFamily R r₀ a b c,
    ∑ f, (PadicComplexValuation.fin (F.u f)).depth R * F.e f ≤ 3 / 2 ∧
    1 / 2 + (PadicComplexValuation.fin a).depth R + δ / 2 - 3 / r₀ ≤ ∑ f, (PadicComplexValuation.fin (F.u f)).depth R * (F.e f - 1) := by
  classical
  set U : Fin 3 × Fin (r₀ ^ 2 + 1) → ℕ → ℕ := fun f i => weighted_sum_on_count_fibre r₀ (![a, b, c] f.1 i) f.2
  set d : Fin 3 × Fin (r₀ ^ 2 + 1) → ℝ := fun f => (PadicComplexValuation.fin (U f)).depth R
  have hT f : Tendsto (fun i => Real.log (U f i) / R.J i) (R.U : Filter ℕ) (𝓝 (d f)) :=
    (tendsto_vanishing_bound_and_bounds (h.integrality_of_power_relations (h.weighted_count_fiber_bounds hr f))).1
  have hd f : 0 ≤ d f := (h.finite_valuation_depth_eq (h.weighted_count_fiber_bounds hr f)).2.1
  let F : ThreeColorScaleFamily R r₀ a b c :=
    { ι := {f // 0 < d f}
      v := fun f => f.1.1
      e := fun f => ex r₀ f.1.2
      u := fun f => U f.1
      u' := fun f i => ![a, b, c] f.1.1 i / U f.1 i ^ ex r₀ f.1.2
      he := fun f => exp_div_mem_ball hr _
      eq := fun f i => (Nat.mul_div_cancel' (prime_weight_pow_dvd (h.pow_mul_mem_of_span_mul_le _ i).1.ne' _)).symm
      ok := fun f =>
        ⟨⟨eventually_two_le_of_log_limit f.2 (hT f.1), (h.finite_valuation_depth_eq (h.weighted_count_fiber_bounds hr f.1)).1, fun _ e => by cases e⟩, f.2⟩
      disjoint_span_image_1 := fun f f' eva_108 =>
        Eventually.of_forall fun i => h.coprime_weighted_fibre_sums_1 hr i (Subtype.coe_ne_coe.2 eva_108) }
  refine ⟨F, ?_, ?_⟩
  · show ∑ f : {f // 0 < d f}, d f * (ex r₀ f.1.2 : ℝ) ≤ 3 / 2
    rw [sum_positive_support_eq_sum hd (fun f => (ex r₀ f.2 : ℝ))]
    refine le_of_tendsto'
      (tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const (ex r₀ f.2 : ℝ)) fun i =>
      le_of_eq_of_le ?_ ((div_le_iff₀ (h.scale_j_pos i)).2 (h.bound_of_disjoint_prime_supports (r := r₀) i))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => by ring
  · show 1 / 2 + R.hom_100 (fun i => Real.log (a i)) + δ / 2 - 3 / r₀ ≤
      ∑ f : {f // 0 < d f}, d f * ((ex r₀ f.1.2 : ℝ) - 1)
    rw [sum_positive_support_eq_sum hd (fun f => (ex r₀ f.2 : ℝ) - 1)]
    have ha := (tendsto_vanishing_bound_and_bounds (h.integrality_of_power_relations (u := a) fun i =>
      ⟨(h.pos i).1, by have := h.add i; omega⟩)).1
    have hL := (ha.add (log_ratio_tendsto_half h)).add_const (δ / 2 - 3 / r₀)
    have hR := tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const ((ex r₀ f.2 : ℝ) - 1)
    have key := le_of_tendsto_of_tendsto' hL hR fun i => ?_
    · linarith
    have blo_104 := h.scale_j_pos i
    calc _ = (Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r₀) * R.J i) / R.J i := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ blo_104.ne']
      _ ≤ (∑ f, Real.log (U f i) * ((ex r₀ f.2 : ℝ) - 1)) / R.J i :=
          div_le_div_of_nonneg_right (h.log_sum_le_weighted_fibre_sum hr i) blo_104.le
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => by ring

end CoprimeTripleSequence

theorem small_range_of_coordinate_lift (R : UltrafilterScale) {τ : Fin 7 → ℝ≥0} (hτ : ∀ l, 0 < τ l) (y : WittCoordinateLift ℤ) : SmallRangeSequence R τ fun l => (y l : prime_measure_index_1) := by
  have blo_104 : Tendsto R.J (R.U : Filter ℕ) atTop := R.blo_104.mono_left R.hU
  intro l
  refine ⟨⟨|(y l : ℝ)|, (blo_104.eventually_ge_atTop 1).mono fun i hi => ?_⟩, ?_⟩
  · have h0 : 0 ≤ |(y l : ℝ)| := abs_nonneg _
    have := Real.add_one_le_exp (|(y l : ℝ)| * R.J i)
    simp only [Pi.intCast_apply, Int.cast_id]
    nlinarith
  · have : Tendsto (fun i => Real.log (max 1 |((y l : prime_measure_index_1) i : ℝ)|) / R.J i)
        (R.U : Filter ℕ) (𝓝 0) := by
      simp only [Pi.intCast_apply, Int.cast_id]
      exact tendsto_const_nhds.div_atTop blo_104
    rw [show R.hom_100 _ = 0 from this.limUnder_eq]
    exact_mod_cast hτ l

end Ari_102.Pri_101
