import P.IsIntegralOfPrimeLocalTests_M62199
import P.ExistsUniformLatticeBound_M39323

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace BinaryPolynomial_1
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Z₀ Z : CompactChartedSpace n}

theorem pullback_section_apply (Φ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) (x : Z₀.M) : adjoin_generator_comparison Φ c x = c (Φ x) := rfl

theorem mem_pullback_section_source {Φ : Z₀.M ≃ₜ Z.M} {c : AnalyticLocalSection n Z.M} {x : Z₀.M} : x ∈ (adjoin_generator_comparison Φ c).source ↔ Φ x ∈ c.source := by
  simp [adjoin_generator_comparison]

theorem transport_section_target (Φ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) : (adjoin_generator_comparison Φ c).target = c.target := by
  simp [adjoin_generator_comparison]

theorem exists_period_uniformization_lift (Φ : Z₀.M ≃ₜ Z.M) (c c' : AnalyticLocalSection n Z.M) (y : E n) : trdeg_of_independent_coordinate_polynomials (adjoin_generator_comparison Φ c) (adjoin_generator_comparison Φ c') y = trdeg_of_independent_coordinate_polynomials c c' y := by
  have e : (adjoin_generator_comparison Φ c') ∘ (adjoin_generator_comparison Φ c).symm = c' ∘ c.symm := by
    funext z
    change c' (Φ (Φ.symm (c.symm z))) = c' (c.symm z)
    rw [Φ.apply_symm_apply]
  unfold trdeg_of_independent_coordinate_polynomials
  rw [e]

theorem transport_section_image_preimage (Φ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) (B : Set Z.M) : adjoin_generator_comparison Φ c '' (Φ ⁻¹' B) = c '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Φ.symm z, ?_, ?_⟩
    · rw [Set.mem_preimage, Φ.apply_symm_apply]
      exact hz
    · rw [pullback_section_apply, Φ.apply_symm_apply]

def exi_101 (G : ExteriorOperatorData n V) (Φ : Z₀.M ≃ₜ Z.M) (u : Z.M → V) (x : Z₀.M) : V :=
  G.Γ (section_linearization (adjoin_generator_comparison Φ (chartAt (E n) (Φ x))) (adjoin_generator_comparison Φ (chartAt (E n) (Φ x)) x)) (u (Φ x))

theorem exists_ring_model_of_galois_rat_func (H : DifferentialHypotheses) (Z : CompactChartedSpace n) : ∃ (m : ℕ) (c : Fin m → AnalyticLocalSection n Z.M) (A : Fin m → Set (E n)),
    (∀ l, is_regular_section (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) ∧ ∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l := by
  obtain ⟨m, c, A, χ, hp⟩ : ∃ (m : ℕ) (c : Fin m → AnalyticLocalSection n Z.M) (A : Fin m → Set (E n)) (χ : Fin m → E n → ℝ),
      ChartPartitionOfUnity Z c A χ := by
    obtain ⟨m, x, A, χ, hp, -⟩ := H.intermediate_field_property_2.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
      fun x => ⟨Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ _, univ_mem⟩
    exact ⟨m, _, A, χ, hp⟩
  refine ⟨m, c, A, fun l => ⟨((H.D1 n Z).1 _ (hp.integral_of_derivation_valuation_bounds l)).1, (hp.test l).1, hp.sub l⟩, fun z => ?_⟩
  by_contra hn
  have e : ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) z = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hz : z ∈ (c l).source
    · have h0 : χ l (c l z) = 0 := (hp.test l).2.2 _ fun hA => hn ⟨l, hz, hA⟩
      rw [Set.indicator_of_mem hz, h0]
      norm_num
    · exact Set.indicator_of_notMem hz _
  exact zero_ne_one (e.symm.trans (hp.sum z))

variable [FiniteDimensional ℂ V]

theorem eval_coordinate_representation (H : DifferentialHypotheses) (G : ExteriorOperatorData n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : chart_homeomorphism_compatible Φ) (u : Z.M → V) {c : AnalyticLocalSection n Z.M} (hc : is_regular_section c)
    {y : E n} (hy : y ∈ c.target) : G.rep (exi_101 G Φ u) (adjoin_generator_comparison Φ c) y = G.rep u c y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, Φ x ∈ c.source ∧ y = c (Φ x) :=
    ⟨Φ.symm (c.symm y), by rw [Φ.apply_symm_apply]; exact c.map_target hy, by rw [Φ.apply_symm_apply, c.right_inv hy]⟩
  have h1 : is_regular_section (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds (Φ x))).1
  have b := ((H.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 hΦ).2
  have m1 : x ∈ (adjoin_generator_comparison Φ (chartAt (E n) (Φ x))).source := mem_pullback_section_source.2 (mem_chart_source _ _)
  have e1 := (((H.D2 n V G Z₀).1 (exi_101 G Φ u) x).2 _ (b c hc) (mem_pullback_section_source.2 hx)).2 _ (hΦ (Φ x)) m1
  have e2 := (((H.D2 n V G Z).1 u (Φ x)).2 c hc hx).2 _ h1 (mem_chart_source _ _)
  have spe_100 : G.rep (exi_101 G Φ u) (adjoin_generator_comparison Φ (chartAt (E n) (Φ x))) (adjoin_generator_comparison Φ (chartAt (E n) (Φ x)) x) = u (Φ x) := by
    have i := ((H.D1 n Z₀).2.2.1 _ (hΦ (Φ x)) _ ((adjoin_generator_comparison Φ (chartAt (E n) (Φ x))).map_source m1)).2.1
    have g := H.G2 n V G
    unfold ExteriorOperatorData.rep
    rw [(adjoin_generator_comparison Φ (chartAt (E n) (Φ x))).left_inv m1]
    unfold exi_101
    change (G.Γ _ * G.Γ _) (u (Φ x)) = _
    rw [← g.2.1, i, g.1]
    rfl
  rw [spe_100, exists_period_uniformization_lift, pullback_section_apply] at e1
  rw [e1, e2, ((H.D2 n V G Z).1 u (Φ x)).1]

theorem local_section_condition_transport (H : DifferentialHypotheses) (G : ExteriorOperatorData n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : chart_homeomorphism_compatible Φ) {u : Z.M → V} (hu : locally_smooth_in_sections (G.rep u)) :
    locally_smooth_in_sections (G.rep (exi_101 G Φ u)) := by
  refine (H.D2 n V G Z₀).2.1 _ fun x => ⟨adjoin_generator_comparison Φ (chartAt (E n) (Φ x)), hΦ _, mem_pullback_section_source.2 (mem_chart_source _ _), ?_⟩
  have h1 : is_regular_section (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds (Φ x))).1
  have hy : chartAt (E n) (Φ x) (Φ x) ∈ (chartAt (E n) (Φ x)).target := mem_chart_target _ _
  rw [pullback_section_apply]
  refine (((H.D2 n V G Z).2.2.1 u hu).2 _ h1 _ hy).1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) (Φ x)).open_target.mem_nhds hy] with y hy' using eval_coordinate_representation H G hΦ u h1 hy'

theorem prime_specialization_of_uniformizer (H : DifferentialHypotheses) (G : ExteriorOperatorData n V) (K₀ : ProjectiveImageCriterion G Z₀) (K : ProjectiveImageCriterion G Z) (Φ : Z₀.M ≃ₜ Z.M) (hΦ : chart_homeomorphism_compatible Φ) :
    ∃ e, projective_pullback_compatible K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v := by
  have cont_diff_at_smul_fderiv_apply : ∀ s, locally_smooth_in_sections (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have h_loc_22397 : ∀ s, locally_smooth_in_sections (G.rep (K₀.ι s)) := fun s => (K₀.range _).1 ⟨s, rfl⟩
  have b := ((H.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 hΦ).2
  choose f hf using fun s => (K₀.range _).2 (local_section_condition_transport H G hΦ (cont_diff_at_smul_fderiv_apply s))
  have r : ∀ s (c : AnalyticLocalSection n Z.M), is_regular_section c → ∀ y ∈ c.target, G.rep (K₀.ι (f s)) (adjoin_generator_comparison Φ c) y = G.rep (K.ι s) c y :=
    fun s c hc y hy => by rw [hf]; exact eval_coordinate_representation H G hΦ _ hc hy
  have fa : ∀ s t, f (s + t) = f s + f t := fun s t => K₀.inj (by
    rw [map_add K₀.ι, hf, hf, hf, map_add K.ι]
    funext x
    simp only [exi_101, Pi.add_apply, map_add])
  have fs : ∀ (a : ℂ) s, f (a • s) = a • f s := fun a s => K₀.inj (by
    rw [map_smul K₀.ι, hf, hf, map_smul K.ι]
    funext x
    simp only [exi_101, Pi.smul_apply, map_smul])
  obtain ⟨m, c, A, hA, local_orbit_comparison⟩ := exists_ring_model_of_galois_rat_func H Z
  obtain ⟨C, hC⟩ := (H.MeasureContinuity_1 n V G Z₀ K₀).2.2.2.1 m (fun l => adjoin_generator_comparison Φ (c l)) A
    (fun l => ⟨b _ (hA l).1, (hA l).2.1, (hA l).2.2.trans (transport_section_target Φ (c l)).ge⟩)
    fun x => (local_orbit_comparison (Φ x)).imp fun l h => ⟨mem_pullback_section_source.2 h.1, h.2⟩
  choose D padic_field_derivation hD using fun l => (H.MeasureContinuity_1 n V G Z K).2.2.1 (c l) (A l) (hA l).1 (hA l).2.1 (hA l).2.2
  have norm_sq_mul_pow_le_sum_of_squares : ∀ s, ‖f s‖ ≤ Real.sqrt (|C| * ∑ l, D l) * ‖s‖ := fun s => by
    refine exists_uniform_lattice_bound_1 (norm_nonneg s) (fun l => integral_nonneg fun y => sq_nonneg _) padic_field_derivation (hC (f s)) fun l => ?_
    refine le_of_eq_of_le (set_integral_congr_on_open (c l).open_target (hA l).2.2 fun y hy => ?_) (hD l s).1
    exact congrArg (fun w => ‖w‖ ^ 2) (r s (c l) (hA l).1 y hy)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, fa⟩, fs⟩ _ norm_sq_mul_pow_le_sum_of_squares, fun c hc s y hy => r s c hc y hy, fun u v => ?_⟩
  change K₀.P.Q (f u) (f v) = K.P.Q u v
  have p₀ := (H.NormContinuity_2 n V G Z₀).1 _ _ (h_loc_22397 (f u)) (h_loc_22397 (f v))
  have p := (H.NormContinuity_2 n V G Z).1 _ _ (cont_diff_at_smul_fderiv_apply u) (cont_diff_at_smul_fderiv_apply v)
  have v₀ := K₀.compact_chart_density_gluing.1
  have v₁ := K.compact_chart_density_gluing.1
  refine ((H.ContinuousDifferentiation n V G Z₀ K₀).2.2.2.2.2.2.2.1 _ _).trans (Eq.trans ?_ ((H.ContinuousDifferentiation n V G Z K).2.2.2.2.2.2.2.1 _ _).symm)
  refine compact_product_measure_estimate K₀.μ K.μ Φ Φ.continuous (fun l => (c l).source) (fun l => (c l).open_source)
    (fun z => (local_orbit_comparison z).imp fun l h => h.1) p₀.1 p.1 fun l B hB mul_pair_indexed_matrix_apply => ?_
  refine (p₀.2 _ K₀.compact_chart_density_gluing (adjoin_generator_comparison Φ (c l)) (b _ (hA l).1) (Φ ⁻¹' B) (fun x hx => mem_pullback_section_source.2 (hB hx)) (Φ.continuous.measurable mul_pair_indexed_matrix_apply)).trans
    (Eq.trans ?_ (p.2 _ K.compact_chart_density_gluing (c l) (hA l).1 B hB mul_pair_indexed_matrix_apply).symm)
  rw [transport_section_image_preimage]
  refine set_integral_congr_on_open (c l).open_target ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (c l).map_source (hB hz)
  · rw [r u _ (hA l).1 y hy, r v _ (hA l).1 y hy]

end BinaryPolynomial_1

theorem measure_differential_control : DifferentialHypotheses → smooth_continuity_condition := fun H _ _ _ _ _ G _ K _ K₀ Φ hΦ => BinaryPolynomial_1.prime_specialization_of_uniformizer H G K₀ K Φ hΦ

end ProjectiveVarieties_1.centralizes_rational_vector
