import P.FiniteExponentialBound_M22894
import P.IntegerCoordinateSplitLeftInverse_M46824
import P.FiniteMeasureSpec_M51753
import P.ResidueFiniteness_M67283
import P.FiniteSetConditionHolds_M33282
import P.FiniteMeasureConditionHolds_M05779
import P.FiniteMeasureCriterion_M27668
import P.MeasureOrLeAdd_M48256
import P.FiniteTypeConditionHolds_M57678
import P.ResidueAverageConditionHolds_M85853
import P.FiniteExponentialEstimate_M77414
import P.FiniteResidueMeasureProperty_M48325

namespace w_arith.E

theorem residue_measure_theorem : residue_measure_condition_3 :=
  finite_measure_criterion w_arith.E.RelationTerm.finite_measure_spec
    w_arith.E.RelationTerm.finite_measure_condition_holds_1
    w_arith.E.RelationTerm.char_zero_coordinate_data_permute
    w_arith.E.RelationTerm.finite_type_criterion_3
    w_arith.E.RelationTerm.residue_measure_condition_holds_1
    w_arith.E.RelationTerm.real_exponential_result
    w_arith.E.RelationTerm.finite_exponential_result
    w_arith.E.RelationTerm.finite_measure_condition_holds
    w_arith.E.RelationTerm.finite_set_condition_holds
    w_arith.E.RelationTerm.residue_average_condition_holds
    w_arith.E.RelationTerm.finite_index_condition_holds
    w_arith.E.RelationTerm.residue_filtration_condition_holds
    w_arith.E.RelationTerm.residue_measure_condition_holds
    w_arith.E.RelationTerm.finite_exponential_estimate
    w_arith.E.RelationTerm.finite_measure_criterion_1
    w_arith.E.RelationTerm.modular_measure_criterion
    w_arith.E.RelationTerm.finite_residue_criterion_holds
    w_arith.E.RelationTerm.finite_residue_measure_bound_2
    w_arith.E.RelationTerm.modular_measure_condition_holds
    w_arith.E.RelationTerm.finite_residue_result
    w_arith.E.RelationTerm.residue_distribution_result
    w_arith.E.RelationTerm.residue_finiteness
    w_arith.E.RelationTerm.finite_measure_property_1
    w_arith.E.RelationTerm.finite_measure_result
    w_arith.E.RelationTerm.finite_residue_measure_property
    w_arith.E.RelationTerm.modular_measure_result
    w_arith.E.RelationTerm.finite_type_condition_holds

end w_arith.E
