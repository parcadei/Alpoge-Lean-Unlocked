import P.TransferOfSurjectiveReindexing_M21966
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace w_arith.UniformTestBounds.IntegralFieldExtensions_5
open has_bounded_polynomial_representation.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]

omit [IsAlgClosed K] [CharZero K] [Mie_100 K L] in
theorem top_valuation_subring_to_subring : (⊤ : ValuationSubring K).toSubring = ⊤ := by
  ext x
  simp

theorem finite_extension_fraction_field_bound (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {y : L} (hy : y ∈ preserves_product_and_polynomial_of_approx W.toSubring f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen W.toSubring {f} := by
  have hc := h.closure K L W hW f hf
  obtain ⟨p, hp, hpW⟩ := hc.2.2.2.2.2.1 y hy
  have hp' : ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) = aeval f p := hp
  rw [hp']
  exact adjoin_root_elim_eq (Set.mem_singleton f) hpW

theorem trace_mem_simple_generated_ring (h : AffineRatioCoverBounds) {f : L} (hf : Transcendental K f) {y : L}
    (hy : y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen (⊤ : Subring K) {f} := by
  rw [← top_valuation_subring_to_subring] at hy ⊢
  exact finite_extension_fraction_field_bound h ⊤ (fun _ => trivial) hf hy

theorem exists_integral_coeff_polynomial_eval (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (c : K⟮f⟯) (hc : (c : L) ∈ preserves_product_and_polynomial_of_approx W.toSubring f) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ aeval f p = (c : L) := by
  have := finite_dimensional_of_transcendental hf
  obtain ⟨p, hp, hpW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hc
  have hp' : ((Algebra.trace K⟮f⟯ L (algebraMap K⟮f⟯ L c) : K⟮f⟯) : L) = aeval f p := hp
  rw [Algebra.trace_algebraMap] at hp'
  have hn : (finrank K⟮f⟯ L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hi : (finrank K⟮f⟯ L : K)⁻¹ ∈ W := by simpa using hW ((finrank K⟮f⟯ L : ℚ)⁻¹)
  refine ⟨Polynomial.C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact W.mul_mem _ _ hi (hpW j)
  · have e : ((finrank K⟮f⟯ L • c : K⟮f⟯) : L) = algebraMap K L (finrank K⟮f⟯ L : K) * (c : L) := by
      rw [map_natCast, ← nsmul_eq_mul]
      exact map_nsmul (algebraMap K⟮f⟯ L) _ c
    rw [map_mul, aeval_C, ← hp', e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem minpoly_coeff_mem_approx_ring (R : Subring K) {f : L} (hf : Transcendental K f) {z : L} (hz : z ∈ preserves_product_and_polynomial_of_approx R f) (i : ℕ) :
    (((minpoly K⟮f⟯ z).coeff i : K⟮f⟯) : L) ∈ preserves_product_and_polynomial_of_approx R f := by
  have := finite_dimensional_of_transcendental hf
  obtain ⟨p, hp, hpz⟩ := mem_integral_closure_adjoin_iff.1 hz
  have hle : gen R {f} ≤ K⟮f⟯.toSubring :=
    gen_mono_of_span_le.2 ⟨fun a _ => K⟮f⟯.algebraMap_mem a, fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K f⟩
  let ι : gen R {f} →+* K⟮f⟯ := (gen R {f}).subtype.codRestrict K⟮f⟯ fun x => hle x.2
  have hι : (algebraMap K⟮f⟯ L).comp ι = algebraMap (gen R {f}) L := RingHom.ext fun _ => rfl
  have h1 : minpoly K⟮f⟯ z ∣ p.map ι := minpoly.dvd _ _ (by rw [aeval_def, eval₂_map, hι]; exact hpz)
  have h2 := Polynomial.map_dvd (algebraMap K⟮f⟯ L) h1
  rw [Polynomial.map_map, hι] at h2
  have h3 := isIntegral_coeff_of_dvd p _ hp
    ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map (algebraMap K⟮f⟯ L)) h2 i
  rw [coeff_map] at h3
  exact mem_integral_closure_adjoin_iff.2 h3

theorem exists_monic_lift_of_integral (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ preserves_product_and_polynomial_of_approx W.toSubring f) :
    ∃ G : K[X][Y], G.Monic ∧ (∀ i j, (G.coeff i).coeff j ∈ W) ∧
      G.map (aeval f).toRingHom = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  have := finite_dimensional_of_transcendental hf
  have key := fun i => exists_integral_coeff_polynomial_eval h W hW hf _ (minpoly_coeff_mem_approx_ring W.toSubring hf hz i)
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮f⟯) z)).map (algebraMap K⟮f⟯ L)
  have hl : (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) ∈ lifts (aeval f : K[X] →ₐ[K] L).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨p, -, hp⟩ := key i
    exact ⟨p, by rw [coeff_map]; exact hp⟩
  obtain ⟨G, hG, -, h_measurable_43⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨G, h_measurable_43, fun i j => ?_, hG⟩
  obtain ⟨p, hpW, hp⟩ := key i
  have e : aeval f (G.coeff i) = aeval f p := by
    have := congrArg (fun g => Polynomial.coeff g i) hG
    simp only [coeff_map] at this
    rw [hp]
    exact this
  rw [transcendental_iff_injective.1 hf e]
  exact hpW j

theorem valuation_chart_of_transcendental (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q) (hν : ν.IsMeromorphicUnitAtCusp) (j : Fin m) :
    (Q j).1 f ≤ 1 ∧ (Q j).ev f ∈ W := by
  have hB := h.basic K L W hW
  obtain ⟨a, ha, ho⟩ := hν.1 (ν.sum_abs_log_finite_places_le j) (.inr ⟨j, rfl⟩)
  have h_loc_11090 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
  obtain ⟨hab, hb⟩ := hB.2.2.2.1 (ν.sum_abs_log_finite_places_le j)
  obtain ⟨h_loc_11852, hQ⟩ := hB.2.2.2.2 (Q j)
  have h_ne_zero_128 : f ∈ (ν.sum_abs_log_finite_places_le j).1.V := (ν.coordinate_mem j).1
  have h1 : f - algebraMap K L a ∈ (ν.sum_abs_log_finite_places_le j).ring :=
    (hb _).2.1.2 ⟨sub_mem h_ne_zero_128 (((ν.sum_abs_log_finite_places_le j).1.above a).2 h_loc_11090), (PadicComplexValuation.valuation_exponent_nonneg _ _).1 (by rw [ho]; norm_num)⟩
  have h2 : f ∈ (ν.sum_abs_log_finite_places_le j).ring := by simpa using add_mem h1 ((hab a).2 h_loc_11090)
  have hfc : f ∈ preserves_product_and_polynomial_of_approx W.toSubring f :=
    mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (x := (⟨f, coordinate_mem_generated_field (Set.mem_singleton f)⟩ : gen W.toSubring {f})))
  have h3 : f ∈ (ν.sum_abs_log_finite_places_le j).exists_column_choice_for_det_product f :=
    Subring.subset_closure ⟨f, by simp, h2, 1, one_mem _, map_one _, by rwa [one_mul]⟩
  rw [ν.centre j] at h3
  exact (hQ f).2.1.1 ((h.integral_valuation_test K L W hW f ν.tr _ h_loc_11852).2.2.1 h3)

end w_arith.UniformTestBounds.IntegralFieldExtensions_5
