module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.PolarConeSmulAdd_M19620
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
  (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

theorem loc_pair_pi {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) : Loc fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o) := h.1

theorem padic_differential_locality {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) : Loc fun o => fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o :=
  (R.loc_pair_pi h).comp fun v k => translate_coordinates (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (v.1 k) (-exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (v.2 (R.differential_coordinate_index k)))

theorem transcendence_basis_mod_bound {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) :
    Loc fun o => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)), fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o) :=
  (R.loc_pair_pi h).comp fun v => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (v.2 b))),
    fun k => translate_coordinates (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (v.1 k) (-exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (v.2 (R.differential_coordinate_index k))))

theorem differential_coordinate_degree_zero {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) : (R.differential_coordinate_value X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (mem_polar_cone_of_local (R.padic_differential_locality h))

theorem joint_filtration_degree_zero {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) : (R.joint_observable_filtration X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (mem_polar_cone_of_local (R.transcendence_basis_mod_bound h))

end ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

namespace ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
  (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

theorem polar_cone_finset_sum (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, mem_polar_cone_1 (y i)) : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s y) := by
  show mem_polar_cone_1 ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, mem_polar_cone_1 (y i)) → mem_polar_cone_1 ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.is_dense_of_hypotheses
      exact Ari_102.PrimeLocalAnalysis.PrimeAverages.zero_mem_polar_cone
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.polar_cone_smul_add w.toMaskedCoefficientBounds.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem uniformization_of_compatibility {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    [NeZero GeneratedFunctionAlgebra.q] (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) (k : R.FinitePadicDifferentialData) : siegel_uniformization_1 (X k) := by
  have h1 : siegel_uniformization_1 (exi_114 (fun o k => X k o) (fun o b => SiegelGeometryCoreHypotheses b o)) := h
  exact (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h1)).1 k

theorem auxiliary_algebra_scale_bound {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) (hT : ∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)))
    (hA : SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q) : (R.padic_family_element X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  apply mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average
  exact polar_cone_finset_sum GeneratedFunctionAlgebra.w _ _ fun k _ => R.ℛ.preserved_under_nonneg_shift (X k) (hT k) hA (R.uniformization_of_compatibility h k)

end ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

namespace ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
  (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

theorem siegel_uniformization_component {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    [NeZero GeneratedFunctionAlgebra.q] (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) (b : Fin GeneratedFunctionAlgebra.I) : siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := by
  have h1 : siegel_uniformization_1 (exi_114 (fun o k => X k o) (fun o b => SiegelGeometryCoreHypotheses b o)) := h
  exact (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.uniformization_right h1)).1 b

theorem small_range_algebra_bound {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) (h1 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible) (h2 : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ R.sc'.n) (hA : SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible R.q')
    (p : R.supp) (v : Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L)
    (wed_100 : ∀ b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v b)) : (R.local_differential_average p.1 p.2 v X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  apply mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average
  refine (Ext.polar_cone_smul_add GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds.toExt).2.1 _ _ ?_ ((mem_polar_cone_of_local (R.padic_differential_locality h)).smul _)
  refine polar_cone_finset_sum GeneratedFunctionAlgebra.w _ _ fun b _ => ?_
  have hT : SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).log_terms_le_fractional_powers, (R.L' p).scaled_weight_le_bound, (wed_100 b).2.2.2.1⟩
  exact (R.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) hT hA (R.siegel_uniformization_component h b)).smul _

end ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds
