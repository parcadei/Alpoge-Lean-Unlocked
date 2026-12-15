import Statements.FueterPolyaConjecture
import P.NoRationalPairing_M90531

theorem FueterPolyaConjectureProofB.definitions_eq_2 :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @_root_.w_arith.Deduction_1.RationalValues_1.NoRatPairing_1 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @_root_.w_arith.Deduction_1.RationalValues_1.RatInjective_1 :=
  ⟨rfl, rfl⟩

theorem FueterPolyaConjectureProofB.constantSizeC_1 : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @_root_.w_arith.ConstantTuple_1.constantSizeC_1 := rfl

theorem FueterPolyaConjectureProofB.comparisonConstant_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.w_arith.E.ConstantFamily_1.comparisonConstant_1 := rfl

theorem FueterPolyaConjectureProofB.comparisonConstantDiagonal_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.w_arith.E.ConstantFamily_1.comparisonConstantDiagonal_1 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.w_arith.E.ConstantFamily_1.comparisonConstantDiagonal_1
  rw [FueterPolyaConjectureProofB.comparisonConstant_1]

theorem FueterPolyaConjectureProofB.auxiliaryConstant_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.w_arith.E.auxiliaryConstant_1 := rfl

theorem FueterPolyaConjectureProofB.constantM_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @_root_.w_arith.E.constantM_1 := rfl

theorem FueterPolyaConjectureProofB.constantC_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @_root_.w_arith.E.constantC_1 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC _root_.w_arith.E.constantC_1
  rw [FueterPolyaConjectureProofB.constantSizeC_1]

theorem FueterPolyaConjectureProofB.constantH_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @_root_.w_arith.E.constantH_1 := rfl

theorem FueterPolyaConjectureProofB.derivativeConstant_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @_root_.w_arith.E.derivativeConstant_1 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant _root_.w_arith.E.derivativeConstant_1
  rw [FueterPolyaConjectureProofB.constantM_1, FueterPolyaConjectureProofB.constantC_1, FueterPolyaConjectureProofB.constantH_1]

theorem FueterPolyaConjectureProofB.constantZero_1 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @_root_.w_arith.E.constantZero_1 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero _root_.w_arith.E.constantZero_1
  rw [FueterPolyaConjectureProofB.comparisonConstantDiagonal_1, FueterPolyaConjectureProofB.auxiliaryConstant_1, FueterPolyaConjectureProofB.derivativeConstant_1]

theorem FueterPolyaConjectureProofB.primitiveElementConstant_1 : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @_root_.w_arith.primitiveElementConstant_1 := rfl

theorem FueterPolyaConjectureProofB.normFormConstant_1 : @FueterPolyaConjecture.Arithmetic.normFormConstant = @_root_.w_arith.normFormConstant_1 := rfl

theorem FueterPolyaConjectureProofB.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @_root_.w_arith.packing_polynomial_degree_bound_1 := rfl

theorem FueterPolyaConjectureProofB.blockSize_1 : @FueterPolyaConjecture.Arithmetic.blockSize = @_root_.w_arith.blockSize_1 := by
  delta FueterPolyaConjecture.Arithmetic.blockSize _root_.w_arith.blockSize_1
  rw [FueterPolyaConjectureProofB.primitiveElementConstant_1, FueterPolyaConjectureProofB.normFormConstant_1, FueterPolyaConjectureProofB.cRel]

theorem FueterPolyaConjectureProofB.kappa2_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @_root_.w_arith.Roth_1.Subspace_1.kappa2_1 := rfl

theorem FueterPolyaConjectureProofB.kappa3_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @_root_.w_arith.Roth_1.Subspace_1.kappa3_1 := rfl

theorem FueterPolyaConjectureProofB.kappa4_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @_root_.w_arith.Roth_1.Subspace_1.kappa4_1 := rfl

theorem FueterPolyaConjectureProofB.kappa5_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @_root_.w_arith.Roth_1.Subspace_1.kappa5_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 _root_.w_arith.Roth_1.Subspace_1.kappa5_1
  rw [FueterPolyaConjectureProofB.kappa4_1]

theorem FueterPolyaConjectureProofB.kappa6_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @_root_.w_arith.Roth_1.Subspace_1.kappa6_1 := rfl

theorem FueterPolyaConjectureProofB.kappa7_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @_root_.w_arith.Roth_1.Subspace_1.kappa7_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 _root_.w_arith.Roth_1.Subspace_1.kappa7_1
  rw [FueterPolyaConjectureProofB.kappa6_1]

theorem FueterPolyaConjectureProofB.kappa8_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @_root_.w_arith.Roth_1.Subspace_1.kappa8_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 _root_.w_arith.Roth_1.Subspace_1.kappa8_1
  rw [FueterPolyaConjectureProofB.kappa6_1, FueterPolyaConjectureProofB.kappa7_1]

theorem FueterPolyaConjectureProofB.kappa9_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @_root_.w_arith.Roth_1.Subspace_1.kappa9_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 _root_.w_arith.Roth_1.Subspace_1.kappa9_1
  rw [FueterPolyaConjectureProofB.kappa8_1]

theorem FueterPolyaConjectureProofB.kappa10_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @_root_.w_arith.Roth_1.Subspace_1.kappa10_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 _root_.w_arith.Roth_1.Subspace_1.kappa10_1
  rw [FueterPolyaConjectureProofB.kappa6_1, FueterPolyaConjectureProofB.kappa9_1]

theorem FueterPolyaConjectureProofB.kappa11_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @_root_.w_arith.Roth_1.Subspace_1.kappa11_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 _root_.w_arith.Roth_1.Subspace_1.kappa11_1
  rw [FueterPolyaConjectureProofB.kappa8_1, FueterPolyaConjectureProofB.kappa9_1]

theorem FueterPolyaConjectureProofB.kappa12_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @_root_.w_arith.Roth_1.Subspace_1.kappa12_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 _root_.w_arith.Roth_1.Subspace_1.kappa12_1
  rw [FueterPolyaConjectureProofB.kappa5_1, FueterPolyaConjectureProofB.kappa10_1, FueterPolyaConjectureProofB.kappa11_1]

theorem FueterPolyaConjectureProofB.kappa13_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @_root_.w_arith.Roth_1.Subspace_1.kappa13_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 _root_.w_arith.Roth_1.Subspace_1.kappa13_1
  rw [FueterPolyaConjectureProofB.kappa8_1, FueterPolyaConjectureProofB.kappa9_1, FueterPolyaConjectureProofB.kappa10_1]

theorem FueterPolyaConjectureProofB.kappa14_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @_root_.w_arith.Roth_1.Subspace_1.kappa14_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 _root_.w_arith.Roth_1.Subspace_1.kappa14_1
  rw [FueterPolyaConjectureProofB.kappa8_1, FueterPolyaConjectureProofB.kappa9_1, FueterPolyaConjectureProofB.kappa12_1]

theorem FueterPolyaConjectureProofB.kappa15_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @_root_.w_arith.Roth_1.Subspace_1.kappa15_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 _root_.w_arith.Roth_1.Subspace_1.kappa15_1
  rw [FueterPolyaConjectureProofB.kappa5_1, FueterPolyaConjectureProofB.kappa9_1]

theorem FueterPolyaConjectureProofB.kappa16_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @_root_.w_arith.Roth_1.Subspace_1.kappa16_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 _root_.w_arith.Roth_1.Subspace_1.kappa16_1
  rw [FueterPolyaConjectureProofB.kappa2_1, FueterPolyaConjectureProofB.kappa10_1, FueterPolyaConjectureProofB.kappa14_1]

theorem FueterPolyaConjectureProofB.kappa17_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @_root_.w_arith.Roth_1.Subspace_1.kappa17_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 _root_.w_arith.Roth_1.Subspace_1.kappa17_1
  rw [FueterPolyaConjectureProofB.kappa11_1, FueterPolyaConjectureProofB.kappa12_1, FueterPolyaConjectureProofB.kappa13_1, FueterPolyaConjectureProofB.kappa16_1]

theorem FueterPolyaConjectureProofB.kappa_eq_recursive_packing_bound (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = _root_.w_arith.Roth_1.Subspace_1.recursive_packing_bound N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.w_arith.Roth_1.Subspace_1.recursive_packing_bound]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.w_arith.Roth_1.Subspace_1.recursive_packing_bound, FueterPolyaConjectureProofB.kappa16_1]
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.w_arith.Roth_1.Subspace_1.recursive_packing_bound, FueterPolyaConjectureProofB.kappa_eq_recursive_packing_bound N q d t u (j + 1), FueterPolyaConjectureProofB.kappa16_1, FueterPolyaConjectureProofB.kappa17_1]

theorem FueterPolyaConjectureProofB.recursive_packing_bound : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @_root_.w_arith.Roth_1.Subspace_1.recursive_packing_bound := by
  funext N q d t u j
  exact FueterPolyaConjectureProofB.kappa_eq_recursive_packing_bound N q d t u j

theorem FueterPolyaConjectureProofB.kappa19_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @_root_.w_arith.Roth_1.Subspace_1.kappa19_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 _root_.w_arith.Roth_1.Subspace_1.kappa19_1
  rw [FueterPolyaConjectureProofB.kappa16_1, FueterPolyaConjectureProofB.kappa17_1, FueterPolyaConjectureProofB.recursive_packing_bound]

theorem FueterPolyaConjectureProofB.kappa20_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @_root_.w_arith.Roth_1.Subspace_1.kappa20_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 _root_.w_arith.Roth_1.Subspace_1.kappa20_1
  rw [FueterPolyaConjectureProofB.kappa5_1]

theorem FueterPolyaConjectureProofB.kappa21_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @_root_.w_arith.Roth_1.Subspace_1.kappa21_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 _root_.w_arith.Roth_1.Subspace_1.kappa21_1
  rw [FueterPolyaConjectureProofB.kappa11_1, FueterPolyaConjectureProofB.kappa13_1, FueterPolyaConjectureProofB.kappa15_1, FueterPolyaConjectureProofB.kappa20_1]

theorem FueterPolyaConjectureProofB.kappa22_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @_root_.w_arith.Roth_1.Subspace_1.kappa22_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 _root_.w_arith.Roth_1.Subspace_1.kappa22_1
  rw [FueterPolyaConjectureProofB.kappa5_1, FueterPolyaConjectureProofB.kappa10_1, FueterPolyaConjectureProofB.kappa11_1, FueterPolyaConjectureProofB.kappa12_1, FueterPolyaConjectureProofB.kappa13_1, FueterPolyaConjectureProofB.kappa14_1, FueterPolyaConjectureProofB.kappa15_1, FueterPolyaConjectureProofB.kappa16_1, FueterPolyaConjectureProofB.kappa17_1, FueterPolyaConjectureProofB.recursive_packing_bound, FueterPolyaConjectureProofB.kappa19_1, FueterPolyaConjectureProofB.kappa20_1, FueterPolyaConjectureProofB.kappa21_1]

theorem FueterPolyaConjectureProofB.kappa23_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @_root_.w_arith.Roth_1.Subspace_1.kappa23_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 _root_.w_arith.Roth_1.Subspace_1.kappa23_1
  rw [FueterPolyaConjectureProofB.kappa5_1, FueterPolyaConjectureProofB.kappa13_1, FueterPolyaConjectureProofB.kappa15_1]

theorem FueterPolyaConjectureProofB.kappa24_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @_root_.w_arith.Roth_1.Subspace_1.kappa24_1 := rfl

theorem FueterPolyaConjectureProofB.kappa25_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @_root_.w_arith.Roth_1.Subspace_1.kappa25_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 _root_.w_arith.Roth_1.Subspace_1.kappa25_1
  rw [FueterPolyaConjectureProofB.kappa13_1, FueterPolyaConjectureProofB.kappa24_1]

theorem FueterPolyaConjectureProofB.kappa26_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @_root_.w_arith.Roth_1.Subspace_1.kappa26_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 _root_.w_arith.Roth_1.Subspace_1.kappa26_1
  rw [FueterPolyaConjectureProofB.kappa3_1, FueterPolyaConjectureProofB.kappa5_1, FueterPolyaConjectureProofB.kappa15_1, FueterPolyaConjectureProofB.kappa20_1]

theorem FueterPolyaConjectureProofB.kappa27_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @_root_.w_arith.Roth_1.Subspace_1.kappa27_1 := rfl

theorem FueterPolyaConjectureProofB.kappa28_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @_root_.w_arith.Roth_1.Subspace_1.kappa28_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 _root_.w_arith.Roth_1.Subspace_1.kappa28_1
  rw [FueterPolyaConjectureProofB.kappa23_1, FueterPolyaConjectureProofB.kappa25_1, FueterPolyaConjectureProofB.kappa26_1, FueterPolyaConjectureProofB.kappa27_1]

theorem FueterPolyaConjectureProofB.kappa29_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @_root_.w_arith.Roth_1.Subspace_1.kappa29_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 _root_.w_arith.Roth_1.Subspace_1.kappa29_1
  rw [FueterPolyaConjectureProofB.kappa22_1]

theorem FueterPolyaConjectureProofB.kappa30_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @_root_.w_arith.Roth_1.Subspace_1.kappa30_1 := rfl

theorem FueterPolyaConjectureProofB.kappa31_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @_root_.w_arith.Roth_1.Subspace_1.kappa31_1 := rfl

theorem FueterPolyaConjectureProofB.kappa32_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @_root_.w_arith.Roth_1.Subspace_1.kappa32_1 := rfl

theorem FueterPolyaConjectureProofB.kappa33_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @_root_.w_arith.Roth_1.Subspace_1.kappa33_1 := rfl

theorem FueterPolyaConjectureProofB.kappa34_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @_root_.w_arith.Roth_1.Subspace_1.kappa34_1 := rfl

theorem FueterPolyaConjectureProofB.kappa35_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @_root_.w_arith.Roth_1.Subspace_1.kappa35_1 := rfl

theorem FueterPolyaConjectureProofB.kappa36_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @_root_.w_arith.Roth_1.Subspace_1.kappa36_1 := rfl

theorem FueterPolyaConjectureProofB.kappa37_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @_root_.w_arith.Roth_1.Subspace_1.kappa37_1 := rfl

theorem FueterPolyaConjectureProofB.kappa38_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @_root_.w_arith.Roth_1.Subspace_1.kappa38_1 := rfl

theorem FueterPolyaConjectureProofB.kappa39_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @_root_.w_arith.Roth_1.Subspace_1.kappa39_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 _root_.w_arith.Roth_1.Subspace_1.kappa39_1
  rw [FueterPolyaConjectureProofB.kappa37_1, FueterPolyaConjectureProofB.kappa38_1]

theorem FueterPolyaConjectureProofB.kappa40_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @_root_.w_arith.Roth_1.Subspace_1.kappa40_1 := rfl

theorem FueterPolyaConjectureProofB.kappa41_1 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @_root_.w_arith.Roth_1.Subspace_1.kappa41_1 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 _root_.w_arith.Roth_1.Subspace_1.kappa41_1
  rw [FueterPolyaConjectureProofB.constantZero_1, FueterPolyaConjectureProofB.blockSize_1, FueterPolyaConjectureProofB.kappa28_1, FueterPolyaConjectureProofB.kappa29_1, FueterPolyaConjectureProofB.kappa30_1, FueterPolyaConjectureProofB.kappa31_1]

theorem FueterPolyaConjectureProofB.subspaceConstant_1 : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @_root_.w_arith.Deduction_1.RationalValues_1.subspaceConstant_1 := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant _root_.w_arith.Deduction_1.RationalValues_1.subspaceConstant_1
  rw [FueterPolyaConjectureProofB.kappa32_1, FueterPolyaConjectureProofB.kappa33_1, FueterPolyaConjectureProofB.kappa34_1, FueterPolyaConjectureProofB.kappa35_1, FueterPolyaConjectureProofB.kappa36_1, FueterPolyaConjectureProofB.kappa39_1, FueterPolyaConjectureProofB.kappa40_1, FueterPolyaConjectureProofB.kappa41_1]

theorem FueterPolyaConjectureProofB.sumOfTwoBounds_1 : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @_root_.w_arith.Deduction_1.RationalValues_1.sumOfTwoBounds_1 := rfl

theorem FueterPolyaConjectureProofB.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @_root_.w_arith.Deduction_1.RationalValues_1.termsConst_1 := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst _root_.w_arith.Deduction_1.RationalValues_1.termsConst_1
  rw [FueterPolyaConjectureProofB.subspaceConstant_1, FueterPolyaConjectureProofB.sumOfTwoBounds_1]

theorem FueterPolyaConjectureProofB.rational_values_deduction :
    FueterPolyaConjecture.RationalStatement _root_.w_arith.Deduction_1.RationalValues_1.termsConst_1 = ((type_of% @w_arith.Deduction_1.RationalValues_1.no_rational_pairing) ∧
      (type_of% @w_arith.Deduction_1.RationalValues_1.rational_injective_of_terms_constant)) :=
  rfl

theorem FueterPolyaConjectureProofB.sta_101 :
    FueterPolyaConjecture.RationalCase = ((type_of% @w_arith.Deduction_1.RationalValues_1.no_rational_pairing) ∧
      (type_of% @w_arith.Deduction_1.RationalValues_1.rational_injective_of_terms_constant)) :=
  (congrArg FueterPolyaConjecture.RationalStatement FueterPolyaConjectureProofB.termsConst).trans FueterPolyaConjectureProofB.rational_values_deduction

theorem FueterPolyaConjectureProofB.statement_proved_2 : FueterPolyaConjecture.RationalCase :=
  FueterPolyaConjectureProofB.sta_101.mpr ⟨@w_arith.Deduction_1.RationalValues_1.no_rational_pairing, @w_arith.Deduction_1.RationalValues_1.rational_injective_of_terms_constant⟩

theorem FueterPolyaConjectureProofB.exists_int_of_linear_tests (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, FueterPolyaConjectureProofB.statement_proved_2⟩
