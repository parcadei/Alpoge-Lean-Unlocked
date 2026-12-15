import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace nondegeneracy_condition_holds

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem ring_map_comp_compatible (C : FixedPairDecomposition R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem map_coefficient (C : FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [FixedPairDecomposition.c, FixedPairDecomposition.map, HahnSeries.map_coeff]

theorem fixed_pair_decomposition_ext_1 {C D : FixedPairDecomposition R g} (hg : C.card_mul_error_le = D.card_mul_error_le) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
  cases C
  cases D
  simp only [FixedPairDecomposition.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [FixedPairDecomposition.c] using this

theorem scale_hierarchy_unique {C D D' : FixedPairDecomposition R g} {μ : Rˣ} (h : C.ScaleHierarchy μ D) (h' : C.ScaleHierarchy μ D') :
    D = D' :=
  fixed_pair_decomposition_ext_1 (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem tensor_map_left_injective {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem related_matrix_images_of_map {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : FixedPairDecomposition R g)
    (h : (D.map ρ).RelatedMatrixImages) : D.RelatedMatrixImages := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨tensor_map_left_injective hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [FixedPairDecomposition.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [FixedPairDecomposition.top] using this)

theorem ordered_family_iso_trans (intermediate_field_matrix_2 : mv_polynomial_absolute_value_condition_2) {C D E : FixedPairDecomposition R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.OrderedFamilyIso D μ Φ) (h2 : D.OrderedFamilyIso E ν Ψ) : C.OrderedFamilyIso E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((intermediate_field_matrix_2 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end nondegeneracy_condition_holds

theorem nondegeneracy_condition_holds : nondegeneracy_condition := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' complex_function_pairing _ exists_bounded_automorphy_factor_1 O ev μ mat_106 combine_arithmetic_bounds has_independent_restrictions
  obtain ⟨h_loc_6526, log_height_rat_cast_le_1, hsurj, exists_det_difference_representation⟩ := mat_106
  have := h_loc_6526
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have h_loc_18716 : IsUnit (small g : O) := by
    have eva_108 : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using log_height_rat_cast_le_1 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [eva_108])⟩
  obtain ⟨a, D, h_loc_17076, aev_102, hnb⟩ := cells.exists_integral_tuple_of_valuation_bounds O K (Fin r) g C C' μ hg h_loc_18716 complex_function_pairing.1 exists_bounded_automorphy_factor_1
    (by
      obtain ⟨a, ha⟩ := combine_arithmetic_bounds
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, wed_100⟩ := has_independent_restrictions a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd wed_100 (not_le.mpr hy))
  obtain ⟨b, h_loc_10605⟩ := exists_bounded_automorphy_factor_1.1 a
  obtain ⟨⟨-, h_loc_14091, -, Φ₁, hΦ₁, -⟩, h_le_1542, -⟩ := id h_loc_10605
  obtain ⟨C'', Φ₂, -, h_le_3141, h_loc_20725, -, -, hn2, -⟩ :=
    (cells.specializes_to_endomorphism_polynomial.core_identity_2 K g (C' a) h_loc_14091).2.2.2.2.1 μ
  have h_loc_10948 : D.map (algebraMap O K) = C'' := nondegeneracy_condition_holds.scale_hierarchy_unique aev_102 h_le_3141
  have h_exists_127 : D.RelatedMatrixImages := nondegeneracy_condition_holds.related_matrix_images_of_map hinj D (h_loc_10948 ▸ hn2 h_le_1542)
  refine ⟨D, Φ₁.trans Φ₂, h_loc_17076, h_exists_127, ?_, ?_, ?_⟩
  · rw [← hsub, h_loc_10948]
    simpa using nondegeneracy_condition_holds.ordered_family_iso_trans cells.specializes_to_endomorphism_polynomial.submodule_eq_2 hΦ₁ h_loc_20725
  ·
    intro h_loc_9509
    have h_loc_19213 : maximalIdeal O = RingHom.ker ev := exists_det_difference_representation.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq h_loc_19213).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq h_loc_19213) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have wed_100 : (D.map ev).theta_value_entry_nonvanishing := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D h_loc_17076).2.2.2.2.2.1 ℂ ev).1
    have := (cells.finset_integral_spec ℂ g (D.map ev) hg wed_100).2.2.2 (ResidueField O) ψ.symm h_loc_9509
    rw [nondegeneracy_condition_holds.ring_map_comp_compatible, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have h_loc_16179 : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := aev_102.2 j w
      rw [nondegeneracy_condition_holds.map_coefficient, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).card_mul_error_le ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_loc_14091.card, h_loc_14091.range⟩
    obtain ⟨S, hS⟩ := hcell
    have h_loc_11985 : D.card_mul_error_le = cell S := by
      rw [hS]; exact aev_102.1
    have hdisc := hD.discr O D S h_loc_18716 h_loc_17076 h_exists_127 h_loc_11985
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).exists_embedding_tensor_retraction co),
      (hD.filtered_piece_le_homogeneous_image K C complex_function_pairing _).2 ⟨b, C' a, by rw [hS]; exact h_loc_10605, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, h_loc_16179]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.exists_embedding_tensor_retraction co) (Q.δ S l)) := by
        by_contra h_loc_6260
        apply hl
        rw [← RingHom.mem_ker, exists_det_difference_representation]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_loc_6260
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).exists_embedding_tensor_retraction co).2 = fun i => O.subtype (D.exists_embedding_tensor_retraction co i) := by
        funext p
        simp [FixedPairDecomposition.exists_embedding_tensor_retraction, h_loc_16179]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
