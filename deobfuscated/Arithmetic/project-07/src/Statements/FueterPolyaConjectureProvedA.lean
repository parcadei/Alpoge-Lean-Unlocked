import Statements.FueterPolyaConjecture
import P.NotOntoNat_M03983

theorem FueterPolyaConjectureProofA.definitions_eq_2 :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @_root_.w_arith.Deduction_1.BinaryValues_1.BinaryPolynomial_1 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.w_arith.Deduction_1.BinaryValues_1.ev ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.w_arith.Deduction_1.BinaryValues_1.val ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @_root_.w_arith.Deduction_1.BinaryValues_1.NotOntoNat_1 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @_root_.w_arith.Deduction_1.BinaryValues_1.PairingUnique_1 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @_root_.w_arith.Deduction_1.BinaryValues_1.NoIntPairing_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FueterPolyaConjectureProofA.sta_101 :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @w_arith.Deduction_1.BinaryValues_1.pairing_unique) ∧
      (type_of% @w_arith.Deduction_1.BinaryValues_1.not_onto_nat) ∧
      (type_of% @w_arith.Deduction_1.BinaryValues_1.no_integer_pairing)) :=
  rfl

theorem FueterPolyaConjectureProofA.statement_proved_2 : FueterPolyaConjecture.IntegerStatement :=
  ⟨@w_arith.Deduction_1.BinaryValues_1.pairing_unique,
    @w_arith.Deduction_1.BinaryValues_1.not_onto_nat,
    @w_arith.Deduction_1.BinaryValues_1.no_integer_pairing⟩
