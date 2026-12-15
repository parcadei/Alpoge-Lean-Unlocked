import P.FinitePadicDifferentialData_M98757

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

open SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem reverse_map_of_injective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem formally_unramified_derivative_quotient {O : Type} [CommRing O] (b : O[X])
    (h : IsCoprime b (derivative b)) :
    Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {b, derivative b}) := by
  have htop : Ideal.span {b, derivative b} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := h
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have : Subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Module.subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) _⟩

theorem three_le_minpoly_criterion (hb : SlopeComparisonHypotheses) (C : SmoothCurve_1 ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : IsFunctionField_1 ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ joint_arithmetic_bounds ℚ K) : 3 ≤ C.prime_matrix_condition_of_siegel_geometry := by
  have hfg := hb.algebra_extension_condition
  have : FiniteDimensional ℚ (joint_arithmetic_bounds ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (joint_arithmetic_bounds ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : joint_arithmetic_bounds ℚ K)) :=
      LinearIndependent.of_comp (joint_arithmetic_bounds ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (joint_arithmetic_bounds ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.matrix_continuity_3 ℚ C.field K e _).1 hK'
  have h_mem_990 := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold SmoothCurve_1.prime_matrix_condition_of_siegel_geometry
  rw [hw, h_mem_990.2]
  exact h3

theorem valuation_on_intermediate_field_1 : intermediate_valuation_condition_40 := by
  intro hb h_loc_84 h_loc_7392 h_arg_8635 h_cont_61
  obtain ⟨O, h_loc_6526, a, hO, h2, h_monic_17, exists_weighted_homogeneous_monic_relation, h_arg_9673, hsq, h_loc_7192, hunr, hcop, scaled_root_bound, hc0, hc1⟩ := h_arg_8635
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    h_loc_7392 (a.map O.subtype) h_arg_9673 (by rw [h_monic_17.natDegree_map, exists_weighted_homogeneous_monic_relation])
  have hn1 : FiniteNormalizationCriterion O x a := h_loc_84 ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [h_monic_17.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : FiniteNormalizationCriterion O x⁻¹ a.reverse := h_loc_84 ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← reverse_map_of_injective hinj]; exact hdr) h_loc_7192
    ⟨0, by rw [coeff_zero_reverse, h_monic_17.leadingCoeff]; exact isUnit_one⟩
    (formally_unramified_derivative_quotient _ hcop)
  obtain ⟨C, 𝒳, h_arg_4185, t, i, ⟨e⟩, hiff⟩ := h_cont_61 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, h_arg_4185, t, i, hO, three_le_minpoly_criterion hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨h_ne_zero_1003, h_le_6513⟩ ⟨h_loc_21462, h_le_8625⟩
    rw [scaled_root_bound k c h_ne_zero_1003 h_le_6513, scaled_root_bound k d h_loc_21462 h_le_8625]
  · rw [hiff]
    intro h
    have h0 : (0 : IsLocalRing.ResidueField O) ∈
        {c : IsLocalRing.ResidueField O | aeval c a = 0 ∧ aeval c (derivative a) = 0} := by
      constructor
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hc0
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff, coeff_derivative]
        exact Ideal.mul_mem_right _ _ (by simpa using hc1)
    have hle := h (IsLocalRing.ResidueField O)
    have hempty := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (by simpa using hle))
    rw [hempty] at h0
    exact h0

end w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily
