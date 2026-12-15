import Statements.BogomolovMiyaokaYauDefinitions
import P.BogomolovMiyaokaYauConditionHolds_M04018
import P.CoefficientConditionOfPolynomialSystem_M09252

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYauProof

theorem statement_proved_2 : BogomolovMiyaokaYau.Statement :=
  BogomolovMiyaokaYau_1.iff.mpr ⟨w_arith.ValuedFieldExtensions_5.SchemeSetting_1.coefficient_condition_of_polynomial_system,
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_membership_iff.1,
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_membership_iff.2.1,
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_membership_iff.2.2.1,
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.differential_membership_iff.2.2.2,
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.bogomolov_miyaoka_yau_condition_holds,
    w_arith.ValuedFieldExtensions_5.SchemeSetting_1.scheme_condition_10⟩

end BogomolovMiyaokaYauProof
