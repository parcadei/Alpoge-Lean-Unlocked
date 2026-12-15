module

public import P.PairedFrameCondition_M19073
public import P.TendstoFstUltrafilter_M98904

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FinitePrimeMeasures
open UltrafilterScale

section Index
variable {σ : Type} [Fintype σ]

theorem event_functional_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  exact measureReal_mono fun ω hω => h ω hω

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := by
  exact measureReal_nonneg

theorem product_measure_le_weighted_bound {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % Q α) (Measure.pi fun α => integer_measure (Q α)) ≤
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω) p + valuation_bound_weighted_family (p.map fun x α => x α % Q α) (Measure.pi fun α => integer_measure (Q α)) := by
  have := fun α => is_probability_measure_of_one_le (hQ α)
  have hm' : Measurable fun ω α => Z α ω % Q α :=
    measurable_of_loc ((PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % Q α)
  have : IsProbabilityMeasure (IntegralFieldRealization.map fun ω α => Z α ω % Q α) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf : Measurable fun (x : σ → ℤ) α => x α % Q α := Measurable.of_discrete
  have : IsProbabilityMeasure (p.map fun x α => x α % Q α) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (valuation_bound_triangle _ (p.map fun x α => x α % Q α) _).trans
    (add_le_add (valuation_bound_of_probability (PrimeLocalAnalysis.Loc.wei_100 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem map_integer_coordinates_eq_pi_1 {E : characteristic_locus → σ → ZMod q} (h : siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => integer_measure q := by
  classical
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := is_probability_measure_of_one_le hq
  have hF : Measurable fun ω α => ((E ω α).val : ℤ) :=
    measurable_of_loc (h.1.comp fun e α => ((e α).val : ℤ))
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    map_measureReal_apply hF (measurableSet_singleton c), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, uniform_on_real_singleton (Set.finite_Ico _ _)]
  by_cases hc : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · rw [Finset.prod_congr rfl fun α _ => if_pos (hc α)]
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        funext α
        simp
      · intro hE
        funext α
        simp only [hE, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (hc α).1 (hc α).2
    rw [e]
    have h2 := h.2 fun α => (c α : ZMod q)
    unfold thi_100 at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast
    rw [one_div_pow]
  · push_neg at hc
    obtain ⟨α, hα⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (if_neg hα)]
    convert measureReal_empty (μ := IntegralFieldRealization)
    refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← hω]
    show (0 : ℤ) ≤ ((E ω α).val : ℤ) ∧ ((E ω α).val : ℤ) < q
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (E ω α)⟩

theorem measure_disagreement_le {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → characteristic_locus → ZMod q} (h : siegel_uniformization_1 fun ω α => E α ω) :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q) ≤
      thi_100 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← map_integer_coordinates_eq_pi_1 h]
  refine (map_distance_le_disagreement ((PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun e α => ((e α).val : ℤ))).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  rw [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact hω (funext fun α => by
    show Z α ω % (q : ℤ) = ((E α ω).val : ℤ)
    rw [hc α, ZMod.val_intCast])

theorem modular_reduction_distribution {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → characteristic_locus → ZMod q,
    (siegel_uniformization_1 fun ω α => E α ω) ∧ (thi_100 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q) := by
  obtain ⟨U, hU⟩ : ∃ U : characteristic_locus → σ → ZMod q, siegel_uniformization_1 U := by
    classical
    by_cases h1 : Fintype.card (σ → ZMod q) ≤ 1
    · have : Subsingleton (σ → ZMod q) := Fintype.card_le_one_iff_subsingleton.1 h1
      refine ⟨fun _ => 0, ⟨⟨∅, fun _ _ _ => rfl⟩, fun c => ?_⟩⟩
      have hc : Fintype.card (σ → ZMod q) = 1 := le_antisymm h1 Fintype.card_pos
      rw [hc, PrimeLocalAnalysis.FiniteMeasureModels.probability_eq_one_of_forall fun _ => Subsingleton.elim _ _]
      simp
    · push_neg at h1
      let n : prime_measure_index := (Fintype.card (σ → ZMod q) - 2, 0)
      have hcard : Fintype.card (PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 {n}) =
          Fintype.card (σ → ZMod q) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort ({n} : Finset prime_measure_index) (fun a => SizedAtLeastTwo.size a),
          Finset.prod_singleton]
        show Fintype.card (σ → ZMod q) - 2 + 2 = _
        omega
      let e := Fintype.equivOfCardEq hcard
      refine ⟨fun ω => e (PrimeLocalAnalysis.fin_110 {n} ω),
        ⟨(PrimeLocalAnalysis.FiniteMeasureModels.loc_finite_coordinate_projection {n}).comp e, fun c => ?_⟩⟩
      have h2 := PrimeLocalAnalysis.FiniteMeasureModels.configuration_singleton_measure {n} (e.symm c)
      rw [map_measureReal_apply (PrimeLocalAnalysis.FiniteMeasureModels.measurable_finite_coordinate_projection _)
          (measurableSet_singleton _), hcard] at h2
      exact Eq.trans (congrArg IntegralFieldRealization.real (Set.ext fun ω => e.eq_symm_apply.symm)) h2
  have affine_lie_morphism_of_torsion_fixed : Loc fun ω α => ((U ω α).val : ℤ) := hU.1.comp fun e α => ((e α).val : ℤ)
  have h_loc_24047 : Loc fun ω α => Z α ω % (q : ℤ) := (PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (q : ℤ)
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight affine_lie_morphism_of_torsion_fixed h_loc_24047
  rw [map_integer_coordinates_eq_pi_1 hU, measure_pair_bound_comm] at hg
  refine ⟨fun α => prime_power_lift_condition_reindex g fun ω => U ω α, ⟨hU.1.prime_power_lift_condition_reindex g, fun c => ?_⟩,
    le_trans (event_functional_mono fun ω hω => ?_) hg⟩
  · exact (PrimeLocalAnalysis.frame_matrix_reindex_eq g (hU.1.comp fun e => e = c)).trans (hU.2 c)
  · obtain ⟨α, hα⟩ := hω
    intro heq
    apply hα
    have h1 : ((U (g.1.symm ω) α).val : ℤ) = Z α ω % q := congrFun heq α
    show U (g.1.symm ω) α = (Z α ω : ZMod q)
    rw [← ZMod.intCast_mod (Z α ω) q, ← h1]
    simp

end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def weighted_univariate_substitution [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem weighted_substitution_surjective [DecidableEq σ] {α γ : σ} (eva_108 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (weighted_univariate_substitution α γ b c) := by
  obtain ⟨u, rfl⟩ := hb
  intro y
  refine ⟨Function.update y α (↑u⁻¹ * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · subst hδ
    simp [weighted_univariate_substitution, eva_108.symm]
  · simp [weighted_univariate_substitution, Function.update_apply, hδ]

end Hom

variable {R : UltrafilterScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem eventually_prime_snd : ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2.Prime := by
  exact R.eventually_mem_factorization.mono fun p hp => (Finset.mem_filter.1 hp).2

theorem is_big_o_iff_prime_scale {f g : ℕ × ℕ → ℝ} :
    f =O[R.field_condition_of_adjoint_spectrum] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.prime_scale_filter] fun p => g (p.1, p.2) := by
  have hr : Set.range (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) ∈ R.field_condition_of_adjoint_spectrum :=
    mem_of_superset eventually_prime_snd fun p hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  have hm : Filter.map (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) R.prime_scale_filter = R.field_condition_of_adjoint_spectrum :=
    map_comap_of_mem hr
  have := isBigO_map (k := fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) (l := R.prime_scale_filter)
    (f := f) (g := g)
  rw [hm] at this
  exact this

theorem prime_scale_error_big_o {Z : σ → prime_residue_family} : R.prime_residue_family_condition Z ↔
    (fun p : ℕ × Nat.Primes => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => integer_measure (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.prime_scale_filter] fun p => 1 / R.J p.1 := by
  rw [UltrafilterScale.prime_residue_family_condition, is_big_o_iff_prime_scale]
  simp only [integer_measure, Nat.cast_pow]

theorem eventually_prime_scale_bound : ∀ᶠ p in R.prime_scale_filter, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.ultrafilter_scale_value p.1) := by
  have hL : ∀ᶠ i in (R.U : Filter ℕ), (11 * R.n + 1 : ℝ) ≤ Real.log (R.J i) ∧ 1 ≤ R.J i :=
    ((Real.tendsto_log_atTop.comp index_tendsto_at_top).eventually_ge_atTop _).and
      (index_tendsto_at_top.eventually_ge_atTop 1)
  rw [R.eventually_prime_pair_iff]
  filter_upwards [R.eventually_mem_factorization, R.first_projection_converges.eventually hL] with p hw h_loc_1625 hP
  show R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ Real.exp (Real.log (R.J p.1) ^ 2)
  obtain ⟨coefficient_norm_4, blo_104⟩ := h_loc_1625
  have hle := (R.mem_exp_cover_of_bounds hw blo_104).2.2.1
  have h_loc_16021 : 0 < R.J p.1 := by linarith
  have hn : (0 : ℝ) ≤ R.n := Nat.cast_nonneg _
  have h2 : Real.log 2 ≤ Real.log (R.J p.1) := by
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : 0 < R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by positivity
  have exh_100 : Real.log (R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n) ≤ Real.log (R.J p.1) ^ 2 := by
    rw [Real.log_mul h_loc_16021.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by
        push_cast
        gcongr
    _ ≤ _ := (Real.log_le_iff_le_exp hpos).1 exh_100

theorem eventually_mul_le_exp {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations Q))
    (h : R.hom_100 (fun i => Real.log (Q i)) < R.hom_100 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have h_le_1544 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp index_tendsto_at_top
  have hsum := h_le_1544.add hQ.tendsto_log_ratio_and_nonneg.1
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually_lt hz.tendsto_of_controlled_product h, eventually_index_pos] with i hi blo_104
  have h_ne_zero_368 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right blo_104, ← Real.log_mul blo_104.ne' h_ne_zero_368.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos blo_104 h_ne_zero_368)).1 hi).le

theorem eventually_is_unit_prime_power {u : prime_measure_index_1} (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.prime_scale_filter, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  rw [R.eventually_prime_pair_iff]
  filter_upwards [R.eventually_avoid_small_divisors u hu h0] with p hp hP
  show IsUnit ((u p.1 : ℤ) : ZMod (p.2 ^ R.n))
  have hpr : Prime ((p.2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hP
  obtain ⟨a, b, hab⟩ := ((Prime.coprime_iff_not_dvd hpr).2 hp).symm.pow_right (n := R.n)
  have e := congrArg (Int.cast : ℤ → ZMod (p.2 ^ R.n)) hab
  have hz : ((p.2 : ZMod (p.2 ^ R.n))) ^ R.n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at e
  rw [hz, mul_zero, add_zero] at e
  exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans e⟩

theorem prime_scale_of_eventually_surjective [DecidableEq σ] [DecidableEq τ] {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) {Z' : τ → prime_residue_family}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.prime_scale_filter, Function.Surjective (Φ p))
    (int_109 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.prime_power_residue_family_condition Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨h.1.mp (hΦ.mono fun p hs hU => ?_), ?_⟩
  · classical
    refine ⟨hU.1.comp (Φ p), fun c => ?_⟩
    have hcomp := PrimeLocalAnalysis.FiniteMeasureModels.frame_predicate_rename hU.1 (fun x => Φ p x = c) (s := Finset.univ)
      fun _ => Finset.mem_univ _
    have hlo_133 : ∀ b, (Finset.univ.filter fun x => Φ p x = b).card =
        (Finset.univ.filter fun x => Φ p x = c).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (Φ p) (hs b) (hs c)
    have h_le_3987 : Fintype.card (σ → ZMod ((p.2 : ℕ) ^ R.n)) =
        Fintype.card (τ → ZMod ((p.2 : ℕ) ^ R.n)) *
          (Finset.univ.filter fun x => Φ p x = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ p) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
      simp only [hlo_133, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < (Finset.univ.filter fun x => Φ p x = c).card := by
      obtain ⟨x, hx⟩ := hs c
      exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
    refine hcomp.trans ?_
    rw [Finset.sum_congr rfl fun x _ => hU.2 x, Finset.sum_const, nsmul_eq_mul, h_le_3987]
    push_cast
    field_simp
    congr
  · refine (IsBigO.of_bound' (Eventually.of_forall fun p => ?_)).trans h.2
    rw [Real.norm_of_nonneg (frame_weight_nonneg _), Real.norm_of_nonneg (frame_weight_nonneg _)]
    refine event_functional_mono fun ω hω => ?_
    obtain ⟨β, hβ⟩ := hω
    by_contra hc
    push_neg at hc
    apply hβ
    rw [← congrFun (int_109 p ω) β]
    exact congrFun (congrArg (Φ p) (funext hc)) β

end Ari_102.number_field_zeta_condition.FinitePrimeMeasures
