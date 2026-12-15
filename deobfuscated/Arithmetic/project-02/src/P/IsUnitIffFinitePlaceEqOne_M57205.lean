import P.ModelLiftingPrinciples_M83199
import P.DiscriminantSmul_M82064

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.relative_place_values_lower_bound_1
open Genus_1 IsDedekindDomain HeightOneSpectrum


theorem mem_prime_valuation_subring_iff {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem is_unit_iff_finite_place_eq_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_prime_valuation_subring_iff v _).1 u.1.2
    have h2 := (mem_prime_valuation_subring_iff v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have h_loc_23187 : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [mem_prime_valuation_subring_iff, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem mem_maximal_ideal_iff_valuation_lt_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_finite_place_eq_one]
  have := (mem_prime_valuation_subring_iff v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem valuation_subring_finite_place_is_dvr {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem finite_residue_field_at_place {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem derivation_condition_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : CommonFormallyEtaleHypersurfaceChart R) (h : mordell_derivation_hypothesis G) :
    mordell_derivation_hypothesis (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : CommonFormallyEtaleHypersurfaceChart R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [prime_factors_at_chart, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem bounded_filtration_mul_1 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : BoundedFiltration (S : Set K) f)
    (hg : BoundedFiltration (S : Set K) g) : BoundedFiltration (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun weighted_polynomial_degree _ => S.mul_mem (hf _) (hg _)

theorem coordinate_bounds_multiset_add {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : BoundedFiltration (S : Set K) f)
    (hg : BoundedFiltration (S : Set K) g) : BoundedFiltration (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem bounded_filtration_const {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    BoundedFiltration (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem exists_scaled_bounded_filtration {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : BoundedFiltration (S : Set K) y)
    (hz : BoundedFiltration (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ BoundedFiltration (S : Set K) (HahnSeries.C μ * f) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨1, S.one_mem, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    rcases hg with rfl | rfl
    · exact hy
    · exact hz
  | algebraMap r =>
    rw [show algebraMap K K⸨X⸩ r = HahnSeries.C r from LaurentSeries.algebraMap_apply _ _]
    by_cases hr : r ∈ S
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact bounded_filtration_const S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact bounded_filtration_const S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_loc_5653, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_loc_5653, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact coordinate_bounds_multiset_add S (bounded_filtration_mul_1 S (bounded_filtration_const S hν) hfμ) (bounded_filtration_mul_1 S (bounded_filtration_const S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, h_loc_5653, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 h_loc_5653, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact bounded_filtration_mul_1 S hfμ hgν

theorem etale_series_condition_const_mul {K : Type} [Field K] {G : CommonFormallyEtaleHypersurfaceChart K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : etale_chart_series_condition G x X ρ) {b : K} (hb : b ≠ 0) :
    etale_chart_series_condition (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, prime_factors_at_chart, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem value_map_of_derivation_compatibility {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : CommonFormallyEtaleHypersurfaceChart R) : φ (value_1 Δ G) = value_1 Δ (map φ G) := by
  simp only [value_1, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem smooth_form_map_const_mul {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : CommonFormallyEtaleHypersurfaceChart K}
    (hs : IsSmoothForm_1 G) {a : K} (ha : a ≠ 0) : IsSmoothForm_1 (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem bounded_filtration_mono {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : BoundedFiltration S f) (h : S ⊆ T) : BoundedFiltration T f :=
  fun n => h (hf n)

theorem place_extension_comparison {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : ternary_form_condition δ Δ)
    (exists_lift_of_coeff_mem_range : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (fs : absolute_value_comparison_4) (indexed_polynomial_row_prime_matrix_condition : TranscendentalPlaceData)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (wed_100 : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w})
    (G : CommonFormallyEtaleHypersurfaceChart F) (hG : G.IsHomogeneous δ) (hs : IsSmoothForm_1 G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : etale_chart_series_condition (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (h_subset_83 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : BoundedFiltration {t | v t ≤ 1} y)
    (hz : BoundedFiltration {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (value_1 Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → value_1 Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := valuation_subring_finite_place_is_dvr v
  have := valuation_subring_finite_place_is_dvr w
  have := finite_residue_field_at_place w
  set local_valuation_ring := valuationSubringAtPrime F w.maximalIdeal
  set LocalAutomorphismCompatibility := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((exists_lift_of_coeff_mem_range.2.2.1 F E).2.2 w v wed_100 t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((exists_lift_of_coeff_mem_range.2.2.1 F E).2.2 w v wed_100 t).2
  let ι : local_valuation_ring →+* LocalAutomorphismCompatibility := ((algebraMap F E).comp local_valuation_ring.subtype).codRestrict LocalAutomorphismCompatibility
    (fun t => (mem_prime_valuation_subring_iff v _).2 ((hle t).2 ((mem_prime_valuation_subring_iff w _).1 t.2)))
  have hι : ∀ t : local_valuation_ring, ((ι t : LocalAutomorphismCompatibility) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [is_unit_iff_finite_place_eq_one v, hι] at ht
    rw [is_unit_iff_finite_place_eq_one w]
    exact (heq1 _).1 ht⟩
  have h_loc_16179 : ∀ m, (C a * G).coeff m ∈ local_valuation_ring := fun m => by
    rw [coeff_C_mul, mem_prime_valuation_subring_iff]; exact ha m
  let chart_arithmetic_condition : CommonFormallyEtaleHypersurfaceChart local_valuation_ring := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, h_loc_16179 m⟩ : local_valuation_ring)
  have h_loc_12934 : ∀ m, ((chart_arithmetic_condition.coeff m : local_valuation_ring) : F) = (C a * G).coeff m := fun m => by
    simp only [chart_arithmetic_condition, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have h_loc_2234 : map (algebraMap local_valuation_ring F) chart_arithmetic_condition = C a * G := by
    ext m; rw [coeff_map]; exact h_loc_12934 m
  have h_le_7729 : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have h_loc_8689 : chart_arithmetic_condition.IsHomogeneous δ := by
    intro m hm
    exact h_le_7729 (fun h0 => hm (Subtype.ext (by rw [h_loc_12934, h0]; rfl)))
  have h_loc_2920 : map (algebraMap LocalAutomorphismCompatibility E) (map ι chart_arithmetic_condition) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← h_loc_2234, map_map]; rfl
  have com_102 : algebraMap LocalAutomorphismCompatibility E (value_1 Δ (map ι chart_arithmetic_condition)) = algebraMap F E (value_1 Δ (C a * G)) := by
    rw [value_map_of_derivation_compatibility, h_loc_2920, ← value_map_of_derivation_compatibility]
  have h_le_329 : IsSmoothForm_1 (map (algebraMap F E) (C a * G)) := smooth_form_map_const_mul _ hs ha0
  have h_loc_4725 : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := h_le_7729.map _
  have eva_108 : value_1 Δ (map ι chart_arithmetic_condition) ≠ 0 := by
    intro h0
    have h1 := com_102
    rw [h0, map_zero, value_map_of_derivation_compatibility] at h1
    exact EtalePolynomialChart.discriminant_ne_zero_of_smooth (by omega) hΔ _ h_loc_4725 h_le_329 h1.symm
  have h_mem_2379 : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have h_loc_19016 : etale_chart_series_condition (map (algebraMap LocalAutomorphismCompatibility E) (map ι chart_arithmetic_condition)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [h_loc_2920, map_mul, map_C]; exact etale_series_condition_const_mul hb h_mem_2379
  have h_mem_1862 : ∀ r : E, r ∉ LocalAutomorphismCompatibility.toSubring → r⁻¹ ∈ LocalAutomorphismCompatibility.toSubring :=
    fun r hr => (LocalAutomorphismCompatibility.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (LocalAutomorphismCompatibility.toSubring : Set E) := fun t ht => (mem_prime_valuation_subring_iff v t).2 ht
  choose μ hμ hμ0 h_loc_7493 using fun j => exists_scaled_bounded_filtration LocalAutomorphismCompatibility.toSubring h_mem_1862 (bounded_filtration_mono hy hsub)
    (bounded_filtration_mono hz hsub) _ (h_subset_83 j)
  have hrange : (LocalAutomorphismCompatibility.toSubring : Set E) ⊆ ((algebraMap LocalAutomorphismCompatibility E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, BoundedFiltration ((algebraMap LocalAutomorphismCompatibility E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine bounded_filtration_mono ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact bounded_filtration_mul_1 _ (bounded_filtration_const _ (LocalAutomorphismCompatibility.toSubring.prod_mem fun k _ => hμ k)) (h_loc_7493 j)
  have combined_constant_le : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ LocalAutomorphismCompatibility E (map ι chart_arithmetic_condition) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (h_loc_8689.map ι) eva_108 hx h_loc_19016 combined_constant_le hW
  have hR : ∀ t, t ∈ (algebraMap LocalAutomorphismCompatibility E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (mem_prime_valuation_subring_iff v _).1 s.2
  have h_loc_3784 : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have complex_function_pairing : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [h_loc_3784, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun h_loc_14836 => ?_⟩
  · have h1 := hR _ key.1
    rwa [com_102, map_mul, map_pow, complex_function_pairing] at h1
  · have h_loc_16538 : value_1 Δ chart_arithmetic_condition ∉ IsLocalRing.maximalIdeal local_valuation_ring ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible local_valuation_ring
      have h_loc_4282 : ϖ ∈ IsLocalRing.maximalIdeal local_valuation_ring := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have h_mem_703 : ϖ * u ∈ IsLocalRing.maximalIdeal local_valuation_ring := Ideal.mul_mem_right _ _ h_loc_4282
      apply h_loc_14836 (ϖ : F) ((ϖ * u : local_valuation_ring) : F) ((mem_maximal_ideal_iff_valuation_lt_one w _).1 h_loc_4282)
        ((mem_maximal_ideal_iff_valuation_lt_one w _).1 h_mem_703)
      have h2 : algebraMap local_valuation_ring F (value_1 Δ chart_arithmetic_condition) = value_1 Δ (C a * G) := by rw [value_map_of_derivation_compatibility, h_loc_2234]
      rw [← h2, ← hu]
      show (algebraMap local_valuation_ring F) (u * ϖ ^ 2) = algebraMap local_valuation_ring F ϖ * algebraMap local_valuation_ring F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have h_loc_21914 := indexed_polynomial_row_prime_matrix_condition δ Δ hδ hΔ local_valuation_ring chart_arithmetic_condition h_loc_8689 h_loc_16538
    have h_loc_4109 : mordell_derivation_hypothesis (map (IsLocalRing.residue LocalAutomorphismCompatibility) (map ι chart_arithmetic_condition)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact derivation_condition_map _ _ h_loc_21914
    have h1 := hR _ (key.2 h_loc_4109)
    rwa [complex_function_pairing] at h1

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.relative_place_values_lower_bound_1
