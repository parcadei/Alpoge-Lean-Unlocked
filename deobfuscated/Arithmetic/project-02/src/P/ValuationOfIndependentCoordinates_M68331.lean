import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_of_height_one

theorem bounded_sum_absolute_value_mono {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : SublatticeShiftAndTailConditions 𝒜 T) (hST : S ⊆ T) : SublatticeShiftAndTailConditions 𝒜 S := by
  intro c hc
  obtain ⟨J, blo_104, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP h_loc_21733 => blo_104 f hf P (hST hP) h_loc_21733, hu⟩

theorem valuation_of_independent_coordinates {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have h_loc_14139 : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst h_loc_14139
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end field_of_height_one

theorem field_of_height_one : field_generation_condition_1 := by
  intro b h_arg_9395 exists_computable_phase_bound bifiltration_and_deriv_compatibility_of_over ta F _ _ P w O j hO hj hlo_168
  have := field_of_height_one.valuation_of_independent_coordinates w O hO
  obtain ⟨𝒳, Z, t, i, z, eval2_smul_of_is_homogeneous, h_loc_758, hpb, hci, het, hpre⟩ := hlo_168
  obtain ⟨hint, e, he, hloc⟩ := bifiltration_and_deriv_compatibility_of_over F P.C O 𝒳 t i eval2_smul_of_is_homogeneous hpb
  have := b.geometric_valuation_condition_3 F P.C O 𝒳 t i eval2_smul_of_is_homogeneous hpb
  obtain ⟨𝒜, h_loc_18644, h_loc_3113⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, component_mul_projection_apply, h_mem_2474⟩ := b.words' F P.C
  obtain ⟨eL, hme_113⟩ := (b.dedekind_domain_data_1 F P.C).2
  have h_loc_16034 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing_1 y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (hme_113 y).1.symm)
  have hinj : ∀ y y' : P.C.X, localRing_1 y = localRing_1 y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((hme_113 y).1.trans (h.trans (hme_113 y').1.symm)))
  refine h_arg_9395 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry w O j hO hgen hj.1 𝒜 (component_mul_projection_apply P.x).1 (valuations_centered_on (P.Δ : Set P.C.X)) h_loc_18644
    (fun f => (hj.2 f).trans (by rw [← h_mem_2474 P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = localRing_1 y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((h_mem_2474 P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((exists_computable_phase_bound F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [h_loc_16034 y W hW]
    exact (eL y).2
  · refine field_of_height_one.bounded_sum_absolute_value_mono h_loc_3113 ?_
    have key : ∀ y ∈ (insert P.x.exists_balanced_affine_rescaling (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = localRing_1 y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' localRing_1 y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.exists_balanced_affine_rescaling (Set.mem_insert _ _) _ (h_mem_2474 P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end w_arith.SmoothCurve_1
