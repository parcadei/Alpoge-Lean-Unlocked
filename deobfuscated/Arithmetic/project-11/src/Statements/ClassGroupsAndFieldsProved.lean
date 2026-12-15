import Statements.ClassGroupsAndFields
import P.AllCountsWithTowerConstant_M24334

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProof.definitions_eq_2 :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.CountingFields_1.Subfields_1 ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.CountingFields_1.AtMost_1 ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.CountingFields_1.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.CountingFields_1.UnramifiedOutsideWith_1 ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.CountingFields_1.DiscriminantMultiplicityWith_1 ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.CountingFields_1.NearlyLinearWith_1 ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.CountingFields_1.MalleUpperWith_1 ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.CountingFields_1.ClassGroupTorsionWith_1 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.w_arith.Variants_1.ExplicitInequalities_1.Torsion_1.UnramifiedOutsideWith_1 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.w_arith.Variants_1.ExplicitInequalities_1.Torsion_1.DiscriminantMultiplicityWith_1 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.w_arith.Variants_1.ExplicitInequalities_1.Torsion_1.NearlyLinearWith_1 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.w_arith.Variants_1.ExplicitInequalities_1.Torsion_1.MalleUpperWith_1 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.w_arith.Variants_1.ExplicitInequalities_1.Torsion_1.ClassGroupTorsionWith_1 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.fiveExponentialsConstant_1 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.CountsFiveExponentials_1 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.ExplicitBounds_1.CountingFieldsBounds_1.AllCountsWith_1 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.towerConst_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProof.sta_101 :
    ClassGroupsAndFields.Statement = ((type_of% @ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.counts_five_exponentials_1) ∧ (type_of% @ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.all_counts_with_tower_constant)) :=
  rfl

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProof.statement_proved_2 : ClassGroupsAndFields.Statement :=
  ClassGroupsAndFieldsProof.sta_101.mpr ⟨ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.counts_five_exponentials_1, ExplicitBounds_1.CountingFieldsBounds_1.Tow_100.all_counts_with_tower_constant⟩
