module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ExistsThresholdForAuxiliaryResidueBoun_M16973
public import P.ExistsAevalCompatibleSpecialization_M61255
public import P.ValuationComparisonOfLinearForms_M01431
public import P.ExistsReindexedCoordinateBound_M68022

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.auxiliary_parameter_galois_bound (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∃ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) ∧
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      ∀ p ∈ R.lie_102,
        ∑ b, (((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b)) -
            (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
          (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', coordinate_field_const, hP⟩ := BlowupSequenceOpenCover.exists_reindexed_coordinate_bound hH 3 2
  obtain ⟨c₁, h₁⟩ := GaloisFamily_1.exists_threshold_for_auxiliary_residue_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := GaloisFamily_1.exists_aeval_compatible_specialization hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := GaloisFamily_1.valuation_comparison_of_linear_forms (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ coordinate_field_const), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_arg_5990 (le_trans (by omega) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun GeneratedFunctionAlgebra R hx => ?_⟩
  have hx1 : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_le_4468 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ GeneratedFunctionAlgebra R hx2
  have hT' : ∀ (p : R.supp) (b : Fin GeneratedFunctionAlgebra.I), _ := fun p b => (hT p).2 b
  choose v wed_100 using hT'
  refine ⟨v, fun p b => (wed_100 p b).1, fun X SiegelGeometryCoreHypotheses h_le_664 p hp => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  obtain ⟨h_le_5518, hS, hS', hr, hsA, hβ, h_loc_18716, h_loc_12586⟩ := hx₃ GeneratedFunctionAlgebra R hx3 p
  have hB := hx₁ GeneratedFunctionAlgebra R hx1 p hp (v p) (fun b => (wed_100 p b).1) X SiegelGeometryCoreHypotheses h_le_664
  have h_loc_852 : (R.L' p).AffineRelationSystem coordinate_field_const := BlowupSequenceOpenCover.AffineRelationSystem.mono (le_trans (by omega) hc) (R.local_affine_relations p.1 p.2)
  have hPc : ∀ k : R.FinitePadicDifferentialData,
      (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p (R.differential_coordinate_index k))) GeneratedFunctionAlgebra.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) := fun k =>
    hP (R.L' p) h_loc_852 R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses (h_le_5518 X SiegelGeometryCoreHypotheses h_le_664) (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2)
      (fun b => (R.L' p).frame_vanishing_and_independence (v p b)) (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (fun b => (wed_100 p b).1.2.2.2.1) (fun b => (wed_100 p b).2.1)
      hS hS' hr (fun b => (wed_100 p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have h_loc_5694 : ∀ b, _ := fun b => (wed_100 p b).2.2.2 X SiegelGeometryCoreHypotheses h_le_664
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h_loc_5694 b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have spe_100 : ∀ T : Fin GeneratedFunctionAlgebra.I → R.FinitePadicDifferentialData → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b), T b k) = ∑ k, T (R.differential_coordinate_index k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.differential_coordinate_index (fun k => T (R.differential_coordinate_index k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (spe_100 _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have h_le_3716 : 0 ≤ GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg h_loc_12586 h_le_3716)
  nlinarith [hB, e1, e2, h_loc_18716, hP0, mul_nonneg h_loc_12586 h_le_3716]

end ExtendedRiemannHypothesis_1
