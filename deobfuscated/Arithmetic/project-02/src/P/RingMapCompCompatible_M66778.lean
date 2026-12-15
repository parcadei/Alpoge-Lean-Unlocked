import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M95348

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility

open Genus_1.PowerSeriesIntegralModel
open Genus_1.PowerSeriesIntegralModel Set Cone Genus_1
open scoped LaurentSeries

namespace valuation_constraint_of_cell

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem map_map_1 (C : FixedPairDecomposition R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem ring_map_comp_compatible (D : CyclicInvariantDivisor R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := map_map_1 D.toFixedPairDecomposition ρ σ
  simp only [CyclicInvariantDivisor.map, h]
  rfl

theorem map_coefficient (C : FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [FixedPairDecomposition.c, FixedPairDecomposition.map, HahnSeries.map_coeff]

theorem coordinate_factor_map (D : CyclicInvariantDivisor R g n) (ρ : R →+* R') (p : sta_100 n) :
    (D.map ρ).eval2_pderiv_sum_smul_map p = ρ (D.eval2_pderiv_sum_smul_map p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact map_coefficient D.toFixedPairDecomposition ρ j w
  · rfl

theorem fixed_pair_decomposition_ext_1 {C D : FixedPairDecomposition R g} (hg : C.card_mul_error_le = D.card_mul_error_le) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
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

theorem tensor_map_left_injective {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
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

theorem ordered_family_iso_trans (intermediate_field_matrix_2 : Genus_1.mv_polynomial_absolute_value_condition_2) {C D E : FixedPairDecomposition R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.OrderedFamilyIso D μ Φ) (h2 : D.OrderedFamilyIso E ν Ψ) : C.OrderedFamilyIso E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((intermediate_field_matrix_2 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem map_id_pow (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem value_eq_of_coeff_twist (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : value_1 q (Φ y) = value_1 p y := by
  unfold value_1
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem normalized_gap_basis_map (hPL : ResidueMetricCompatibility) (h_loc_12207 : Genus_1.absolute_polynomial_bound) (D : CyclicInvariantDivisor R g n) (wed_100 : D.theta_value_entry_nonvanishing)
    (ρ : R →+* R') : (D.map ρ).theta_value_entry_nonvanishing :=
  ⟨((h_loc_12207 R g D.toFixedPairDecomposition wed_100.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.toFixedPairDecomposition wed_100.1).2 (D.val i) (wed_100.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem coprime_triple_sequence_map (hPL : ResidueMetricCompatibility) (h_loc_12207 : Genus_1.absolute_polynomial_bound) (D : CyclicInvariantDivisor R g n) (wed_100 : D.theta_value_entry_nonvanishing)
    (ρ : R →+* R') (h : D.CoprimeTripleSequence) : (D.map ρ).CoprimeTripleSequence := by
  obtain ⟨T, hT, h_loc_547⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← map_id_pow]
    exact ((h_loc_12207 R g D.toFixedPairDecomposition wed_100.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h_loc_547 j hj).1
  · rw [← map_id_pow]
    have := (((hPL R g D.toFixedPairDecomposition wed_100.1).2 (D.val i) (wed_100.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show value_1 (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (h_loc_547 j hj).2 i, map_zero]

end valuation_constraint_of_cell

theorem valuation_constraint_of_cell : auxiliary_condition_17 := by
  intro algebraic_coordinates_of_basis g n S₀ Q co cell hg hD K _ _ r M M' complex_function_pairing _ exists_bounded_automorphy_factor_1 O ev μ mat_106 combine_arithmetic_bounds has_independent_restrictions
  obtain ⟨h_loc_6526, log_height_rat_cast_le_1, hsurj, exists_det_difference_representation⟩ := mat_106
  have := h_loc_6526
  have hPL := algebraic_coordinates_of_basis.finite_valuation_data
  have h_loc_12207 := algebraic_coordinates_of_basis.cells.specializes_to_endomorphism_polynomial.core_identity_2
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have h_loc_18716 : IsUnit (small g : O) := by
    have eva_108 : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using log_height_rat_cast_le_1 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [eva_108])⟩
  obtain ⟨a, D, h_loc_17076, aev_102, hnb⟩ := algebraic_coordinates_of_basis.base_hypothesis_2.2 O K (Fin r) g n M M' μ hg h_loc_18716 complex_function_pairing.2 exists_bounded_automorphy_factor_1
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
  rw [hsub] at aev_102
  obtain ⟨b, h_loc_10605⟩ := exists_bounded_automorphy_factor_1.1 a
  obtain ⟨⟨-, h_le_1542, -⟩, h_arg_4166, Φ₁, hΦ₁, -⟩ := id h_loc_10605
  obtain ⟨C'', Φ₂, -, h_le_3141, h_loc_20725, hΦ₂, -, hn2, -⟩ :=
    (h_loc_12207 K g (M' a).toFixedPairDecomposition h_arg_4166.1).2.2.2.2.1 μ
  have h_loc_2110 : (M' a).toFixedPairDecomposition.ScaleHierarchy μ (D.toFixedPairDecomposition.map O.subtype) :=
    ⟨aev_102.1, fun j w => aev_102.2 (Sum.inl (j, w))⟩
  have h_loc_10948 : D.toFixedPairDecomposition.map O.subtype = C'' := valuation_constraint_of_cell.scale_hierarchy_unique h_loc_2110 h_le_3141
  have h_exists_127 : D.RelatedMatrixImages := valuation_constraint_of_cell.related_matrix_images_of_map hinj D.toFixedPairDecomposition (h_loc_10948 ▸ hn2 h_le_1542)
  refine ⟨D, Φ₁.trans Φ₂, h_loc_17076, h_exists_127, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.toFixedPairDecomposition.OrderedFamilyIso (D.toFixedPairDecomposition.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [h_loc_10948]
    simpa using valuation_constraint_of_cell.ordered_family_iso_trans algebraic_coordinates_of_basis.cells.specializes_to_endomorphism_polynomial.submodule_eq_2 hΦ₁.1 h_loc_20725
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (valuation_constraint_of_cell.value_eq_of_coeff_twist μ _ _ (fun l => aev_102.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro h_loc_9509
    have h_loc_19213 : IsLocalRing.maximalIdeal O = RingHom.ker ev := exists_det_difference_representation.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq h_loc_19213).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq h_loc_19213) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have wed_100 : (D.map ev).theta_value_entry_nonvanishing := valuation_constraint_of_cell.normalized_gap_basis_map hPL h_loc_12207 D h_loc_17076 ev
    have := valuation_constraint_of_cell.coprime_triple_sequence_map hPL h_loc_12207 (D.map ev) wed_100
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) h_loc_9509
    rw [valuation_constraint_of_cell.ring_map_comp_compatible, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have h_loc_16179 : ∀ p, (M' a).eval2_pderiv_sum_smul_map p = (D.eval2_pderiv_sum_smul_map p : K) := by
      intro p
      have := aev_102.2 p
      rw [valuation_constraint_of_cell.coordinate_factor_map] at this
      simpa using this.symm
    have hcell : (M' a).card_mul_error_le ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_arg_4166.1.card, h_arg_4166.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have h_loc_11985 : D.card_mul_error_le = cell S := by
      rw [hS]; exact aev_102.1
    have hdisc := hD.discr O D S h_loc_18716 h_loc_17076 h_exists_127 h_loc_11985
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).eval2_pderiv_sum_smul_map ∘ co),
      (hD.filtered_piece_le_homogeneous_image K M complex_function_pairing _).2 ⟨b, M' a, by show M.pair_decomposition_compatible_1 (cell S) b (M' a); rw [hS]; exact h_loc_10605,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, h_loc_16179]
      exact (D.eval2_pderiv_sum_smul_map _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.eval2_pderiv_sum_smul_map ∘ co) (Q.δ S l)) := by
        by_contra h_loc_6260
        apply hl
        rw [← RingHom.mem_ker, exists_det_difference_representation]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_loc_6260
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).eval2_pderiv_sum_smul_map ∘ co).2 = fun i => O.subtype (D.eval2_pderiv_sum_smul_map (co i)) := by
        funext p
        simp [h_loc_16179]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
