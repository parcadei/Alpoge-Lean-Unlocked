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

theorem event_functional_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := measureReal_mono fun ω => h ω

theorem frame_weight_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg

theorem product_measure_le_weighted_bound {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % Q α) (Measure.pi fun α => integer_measure (Q α)) ≤
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω) p + valuation_bound_weighted_family (p.map fun x α => x α % Q α) (Measure.pi fun α => integer_measure (Q α)) := by
  have := fun α => is_probability_measure_of_one_le (hQ α)
  exact (valuation_bound_triangle _ _ _).trans (add_le_add (valuation_bound_of_probability (PrimeLocalAnalysis.Loc.wei_100 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem map_integer_coordinates_eq_pi_1 {E : characteristic_locus → σ → ZMod q} (h : siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => integer_measure q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := is_probability_measure_of_one_le (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_of_loc l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniform_on_real_singleton (Set.finite_Ico _ _), hc]
  by_cases combine_arithmetic_bounds : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (combine_arithmetic_bounds α).1 (combine_arithmetic_bounds α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [combine_arithmetic_bounds]
  · obtain ⟨α, hα⟩ := not_forall.1 combine_arithmetic_bounds
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem measure_disagreement_le {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → characteristic_locus → ZMod q} (h : siegel_uniformization_1 fun ω α => E α ω) :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q) ≤
      thi_100 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← map_integer_coordinates_eq_pi_1 h]
  refine (map_distance_le_disagreement ((PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun eva_108 => hcon ⟨α, eva_108⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem modular_reduction_distribution {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → characteristic_locus → ZMod q,
    (siegel_uniformization_1 fun ω α => E α ω) ∧ (thi_100 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q) := by
  obtain ⟨E₀, -, -, h_loc_16118, -⟩ := PrimeLocalAnalysis.finsupp_dual_coordinate_relation (σ → ZMod q) ∅
  have h_loc_24168 : Loc fun ω α => (Z α ω : ZMod q) := (PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => (x α : ZMod q)
  have mul_mem_both : Loc fun ω α => Z α ω % (q : ℤ) := (PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_loc_16118.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := h_loc_16118.1
  obtain ⟨I', hI'⟩ := h_loc_24168
  obtain ⟨g, -, hg⟩ := PrimeLocalAnalysis.exists_residue_coupling_1 (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => integer_measure q)) fun A => by
      rw [← map_integer_coordinates_eq_pi_1 h_loc_16118, measure_pair_bound_comm]
      have h := (abs_sub_le_iff.1 (abs_measure_sub_le_bound (IntegralFieldRealization.map fun ω α => ((E₀ ω α).val : ℤ))
        (IntegralFieldRealization.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_of_loc lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_of_loc mul_mem_both) MeasurableSet.of_discrete] at h
      simpa [thi_100] using h
  exact ⟨fun α ω => prime_power_lift_condition_reindex g E₀ ω α, h_loc_16118.prime_power_lift_condition_reindex g, (event_functional_mono fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def weighted_univariate_substitution [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem weighted_substitution_surjective [DecidableEq σ] {α γ : σ} (eva_108 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (weighted_univariate_substitution α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [weighted_univariate_substitution, hδ, eva_108.symm, ← mul_assoc, hb']
  · simp [weighted_univariate_substitution, hδ]

end Hom

variable {R : UltrafilterScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem eventually_prime_snd : ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2.Prime := by
  filter_upwards [R.eventually_mem_factorization, R.first_projection_converges.eventually (index_tendsto_at_top.eventually_ge_atTop 1)] with p h blo_104
  exact (R.mem_exp_cover_of_bounds h blo_104).1

theorem is_big_o_iff_prime_scale {f g : ℕ × ℕ → ℝ} :
    f =O[R.field_condition_of_adjoint_spectrum] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.prime_scale_filter] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.eventually_prime_pair_iff]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, eventually_prime_snd] with p hp hP using hp hP

theorem prime_scale_error_big_o {Z : σ → prime_residue_family} : R.prime_residue_family_condition Z ↔
    (fun p : ℕ × Nat.Primes => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => integer_measure (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.prime_scale_filter] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact is_big_o_iff_prime_scale

theorem eventually_prime_scale_bound : ∀ᶠ p in R.prime_scale_filter, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.ultrafilter_scale_value p.1) := by
  rw [R.eventually_prime_pair_iff]
  have exh_100 := (Real.tendsto_log_atTop.comp (index_tendsto_at_top (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.eventually_mem_factorization, R.first_projection_converges.eventually (index_tendsto_at_top.eventually_ge_atTop 2), R.first_projection_converges.eventually exh_100]
    with p h blo_104 hl _
  have hP := (R.mem_exp_cover_of_bounds h (by linarith)).2.2.1
  have h_loc_16021 : 0 < R.J p.1 := by linarith
  have h_loc_5274 : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have hlo_200 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log h_loc_16021]
        ring
    _ ≤ Real.exp (R.ultrafilter_scale_value p.1) := by
        rw [ultrafilter_scale_value, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hlo_200)

theorem eventually_mul_le_exp {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations Q))
    (h : R.hom_100 (fun i => Real.log (Q i)) < R.hom_100 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have exh_100 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp index_tendsto_at_top
  have h₁ := exh_100.add hQ.tendsto_log_ratio_and_nonneg.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendsto_of_controlled_product h, eventually_index_pos] with i hi blo_104
  have h_ne_zero_368 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right blo_104, ← Real.log_mul blo_104.ne' h_ne_zero_368.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos blo_104 h_ne_zero_368)).1 hi).le

theorem eventually_is_unit_prime_power {u : prime_measure_index_1} (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.prime_scale_filter, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.eventually_prime_not_dvd u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem prime_scale_of_eventually_surjective [DecidableEq σ] [DecidableEq τ] {Z : σ → prime_residue_family} {E} (h : R.prime_power_residue_family_condition Z E) {Z' : τ → prime_residue_family}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.prime_scale_filter, Function.Surjective (Φ p))
    (int_109 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.prime_power_residue_family_condition Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, is_big_o_of_nonneg_of_eventually_le h.2 (fun _ => frame_weight_nonneg _) (Eventually.of_forall fun p => event_functional_mono fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (PrimeLocalAnalysis.prime_condition_of_surjective _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun eva_108 => hcon ⟨α, eva_108⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (int_109 p ω)) β)

end Ari_102.number_field_zeta_condition.FinitePrimeMeasures
