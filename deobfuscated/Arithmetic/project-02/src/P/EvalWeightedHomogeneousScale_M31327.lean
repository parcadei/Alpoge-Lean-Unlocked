import P.ExistsIndependentSubfamilySpanEq_M22478

namespace w_arith.UniformTestBounds.PolynomialValuation_11
open has_bounded_polynomial_representation.V IsLocalRing Polynomial ValuationSubmonoids

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem exists_eval_encoding {C F : Type} [CommRing C] [Field F] (ρ : C →+* F) (I : Ideal C) (h : ∀ y ∈ I, ρ y ≠ 1) :
    ∃ O : ValuationSubring F, ∀ y, ρ y ∈ O ∧ (y ∈ I → O.valuation (ρ y) < 1) := by
  obtain ⟨O, h1, h2⟩ := (I.map ρ.rangeRestrict).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    exact h y hy (congrArg Subtype.val e)
  exact ⟨O, fun y => ⟨h1 ⟨y, rfl⟩, fun hy => O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hy, rfl⟩)⟩⟩

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem_1 {F : Type} [Field F] (O : ValuationSubring F) {y : F} : O.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem valuation_lt_one_transfer (hU : UniformSectionFrameBounds W U) {a : K} : U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem_1, valuation_lt_one_iff_eq_zero_or_inv_not_mem_1, ← map_inv₀, hU, _root_.map_eq_zero]

theorem div_mem_iff_valuation_le {F : Type} [Field F] (O : ValuationSubring F) {y z : F} (h : z ≠ 0) :
    y / z ∈ O ↔ O.valuation y ≤ O.valuation z := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using h)]

theorem eval_weighted_homogeneous_scale {T : Set (ValuationExtensionWithFrame L W)} (hT : T.Finite) (ne : T.Nonempty) (x0 : x ≠ 0)
    (h : ∀ V : ValuationExtensionWithFrame L W, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) : ∃ a : K, a ≠ 0 ∧
      (∃ V ∈ T, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧ ∀ V ∈ T, x / algebraMap K L a ∈ V.V := by
  choose a ha using h
  obtain ⟨V, hV, homogeneous_relation_matrix⟩ := T.exists_max_image (fun V => W.valuation (a V)) hT ne
  have a0 : a V ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have h_ne_zero_369 : algebraMap K L (a V) ≠ 0 := by simpa using a0
  refine ⟨a V, a0, ⟨V, hV, ha V⟩, fun V' h' => ?_⟩
  rw [div_mem_iff_valuation_le _ h_ne_zero_369, ha, ← div_mem_iff_valuation_le _ h_ne_zero_369, ← map_div₀, V'.above, div_mem_iff_valuation_le _ a0]
  exact homogeneous_relation_matrix V' h'

theorem approximation_mono {R R' : Subring K} (h : R ≤ R') : preserves_product_and_polynomial_of_approx R φ ≤ preserves_product_and_polynomial_of_approx R' φ := fun _ hy =>
  mem_integral_closure_adjoin_iff.2 (integral_of_algebra_map_range_subset (coordinate_condition_of_subfield_le h subset_rfl) (mem_integral_closure_adjoin_iff.1 hy))

theorem exists_local_integral_of_valuation_mem (hφ : φ ∈ U) (hB : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ U'.toSubring) (h : ¬ exists_column_choice_for_det_product W φ U ≤ U'.toSubring) :
    ∃ s ∈ den W U φ, U'.valuation s < 1 := by
  by_contra! c
  refine h fun y hy => (U'.valuation_le_one_iff _).1 ?_
  obtain ⟨s, a, b⟩ := (mem_of_uniform_section_bounds hφ).1 hy
  refine le_trans ?_ ((U'.valuation_le_one_iff _).2 (hB b))
  rw [map_mul]
  exact le_mul_of_one_le_left' (c s a)

theorem clear [IsAlgClosed K] [Mie_100 K L] (hφ : φ ∈ U)
    (top : ∀ x, x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) φ ↔ ∀ Q : PadicComplexValuation K L, Q.1 φ ≤ 1 → Q.1 x ≤ 1)
    (h : ∀ Q : PadicComplexValuation K L, (∀ y ∈ exists_column_choice_for_det_product W φ U, Q.1 y ≤ 1) → Q.1 x ≤ 1) :
    ∃ s ∈ den W U φ, s * x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) φ := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨1, one_mem _, by simp⟩
  have hB : ∀ Q : PadicComplexValuation K L, Q.1 φ ≤ 1 → preserves_product_and_polynomial_of_approx W.toSubring φ ≤ Q.1.valuationSubring.toSubring := fun Q hQ y hy =>
    (top y).1 (approximation_mono le_top hy) Q hQ
  obtain ⟨s, a, b⟩ := exists_common_field_of_same_relations (den W U φ) ((finite_valuation_ne_one (k := K) x0).toFinset.filter fun Q => Q.1 φ ≤ 1)
    (fun Q => Q.1.valuationSubring.toSubring) (fun _ => x) (fun Q hQ s hs => hB Q (Finset.mem_filter.1 hQ).2 hs.1)
    fun Q hQ => by
      by_cases c : exists_column_choice_for_det_product W φ U ≤ Q.1.valuationSubring.toSubring
      · exact ⟨1, one_mem _, by rw [one_mul]; exact h Q c⟩
      obtain ⟨s, a, b⟩ := exists_local_integral_of_valuation_mem hφ (hB Q (Finset.mem_filter.1 hQ).2) c
      obtain ⟨N, hN⟩ := (eventually_valuation_mul_pow_lt Q (Q.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 b) x 0).exists
      exact ⟨s ^ N, pow_mem a N, by rw [mul_comm]; exact hN.le⟩
  refine ⟨s, a, (top _).2 fun Q hQ => ?_⟩
  by_cases c : Q.1 x = 1
  · rw [map_mul, c, mul_one]; exact hB Q hQ a.1
  · exact b Q (by simp [hQ, c])

theorem exists_bounded_coefficient_family (hU : UniformSectionFrameBounds W U) (ci : exists_bounded_irreducible_cover W f⁻¹ = exists_bounded_irreducible_cover W f) (hf : Transcendental K f) (m : ¬ TranslatedFrame K U f) :
    ∃ φ ∈ U, Transcendental K φ ∧ ¬ TranslatedFrame K U φ ∧ exists_bounded_irreducible_cover W f = exists_bounded_irreducible_cover W φ ∧ ∀ T, exists_column_choice_for_det_product W f T = exists_column_choice_for_det_product W φ T := by
  obtain ⟨φ, hφ, rfl | rfl, e⟩ := exists_independent_subfamily_span_eq W U f
  · exact ⟨_, hφ, hf, m, rfl, e⟩
  · exact ⟨_, hφ, fun c => hf (by simpa using c.inv), fun c => m ((Set.ext_iff.1 ci ⟨U, hU, _, c⟩).1 c),
      ci.symm, e⟩

theorem inv_one_sub_mem_of_valuation_lt_one (hx : x ∈ exists_column_choice_for_det_product W f U) (h : U.valuation x < 1) : 1 - x ≠ 0 ∧ (1 - x)⁻¹ ∈ exists_column_choice_for_det_product W f U := by
  have := U.valuation.map_one_sub_of_lt h
  exact ⟨fun e => by simp [e] at this, inv_mem_of_valuation_eq_one_1 (sub_mem (one_mem _) hx) this⟩

end w_arith.UniformTestBounds.PolynomialValuation_11
