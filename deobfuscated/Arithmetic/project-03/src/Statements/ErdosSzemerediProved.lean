import Statements.ErdosSzemeredi
import P.IndependenceBoundsOfModelLiftingJump_M05309

set_option smartUnfolding false in
theorem ErdosSzemerediProof.definitions_eq_2 :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.Corollaries_1.SumProduct_1.sums_1 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.Corollaries_1.SumProduct_1.prods_1 ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.SumProductWith_1 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.ThreeSets_1 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.ManyFoldWith_1 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.ManyTerms_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ErdosSzemerediProof.sta_101 : ErdosSzemeredi.Statement = 
    ((type_of% @Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.three_sets) ∧ (type_of% @Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.many_terms)) :=
  rfl

theorem ErdosSzemerediProof.statement_proved_2 : ErdosSzemeredi.Statement :=
  ErdosSzemerediProof.sta_101.mpr ⟨Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.three_sets, Corollaries_1.SumProduct_1.ExplicitConstantsForm_1.many_terms⟩
