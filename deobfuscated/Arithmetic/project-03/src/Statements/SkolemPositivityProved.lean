import Statements.SkolemPositivity
import P.ListRecurrenceDominantDegreeZero_M30657
import P.PositivitySimple_M89629

theorem SkolemPositivityProof.definitions_eq_2 :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.w_arith.Roth_1.Subspace_1.IsLinearRecurrence_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.w_arith.Roth_1.Subspace_1.recurrenceCharPoly_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @_root_.w_arith.Roth_1.Subspace_1.torsionBound_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @_root_.w_arith.Roth_1.Subspace_1.expPolySum_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.w_arith.Roth_1.Subspace_1.skolemPeriod_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.w_arith.Roth_1.Subspace_1.recurrenceStep_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @_root_.w_arith.Roth_1.Subspace_1.listRecurrence_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.w_arith.Roth_1.Subspace_1.IsSimpleList_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @_root_.w_arith.Roth_1.Positivity_1.IsRecurrence_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @_root_.w_arith.Roth_1.Positivity_1.IsClassForm_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @_root_.w_arith.Roth_1.Positivity_1.IsRecList_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @_root_.w_arith.Roth_1.Positivity_1.dominantModulus_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @_root_.w_arith.Roth_1.Positivity_1.dominantIndices_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @_root_.w_arith.Roth_1.Positivity_1.dominantPart_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @_root_.w_arith.Roth_1.Positivity_1.dominantDegree_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @_root_.w_arith.Roth_1.Positivity_1.dominantLead_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @_root_.w_arith.Roth_1.Positivity_1.dominantCount_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @_root_.w_arith.Roth_1.Positivity_1.IsStableClass_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @_root_.w_arith.Roth_1.Positivity_1.IsOscillatingClass_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @_root_.w_arith.Roth_1.Positivity_1.IsCriticalClass_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @_root_.w_arith.Roth_1.Positivity_1.IsTameClass_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @_root_.w_arith.Roth_1.Positivity_1.ClassesSatisfy_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @_root_.w_arith.Roth_1.Positivity_1.ClassFormExists_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @_root_.w_arith.Roth_1.Positivity_1.ClassFormCount_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @_root_.w_arith.Roth_1.Positivity_1.SignThresholdWith_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @_root_.w_arith.Roth_1.Positivity_1.SignThresholdEffective_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @_root_.w_arith.Roth_1.Positivity_1.ClassDichotomyWith_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @_root_.w_arith.Roth_1.Positivity_1.ClassDichotomyEffective_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @_root_.w_arith.Roth_1.Positivity_1.PositivityDecisionOn_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @_root_.w_arith.Roth_1.Positivity_1.UltimatePositivityDecisionOn_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @_root_.w_arith.Roth_1.Positivity_1.PositivityStableOrOscillating_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @_root_.w_arith.Roth_1.Positivity_1.PositivitySimpleDominant_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @_root_.w_arith.Roth_1.Positivity_1.PositivityTame_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @_root_.w_arith.Roth_1.Positivity_1.PositivityOrderFive_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemPositivityProof.sta_101 :
    SkolemPositivity.Statement = ((type_of% @w_arith.Roth_1.Positivity_1.class_form_exists) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.class_form_count) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.sign_threshold_effective) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.positivity_stable_or_oscillating) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.positivity_tame) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.positivity_simple_dominant) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.positivity_order_five) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.list_recurrence_dominant_degree_zero) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.exists_simple_positivity_decider) ∧
      (type_of% @w_arith.Roth_1.Positivity_1.exists_simple_eventual_positivity_decider)) :=
  rfl

theorem SkolemPositivityProof.statement_proved_2 : SkolemPositivity.Statement :=
  ⟨@w_arith.Roth_1.Positivity_1.class_form_exists,
    @w_arith.Roth_1.Positivity_1.class_form_count,
    @w_arith.Roth_1.Positivity_1.sign_threshold_effective,
    @w_arith.Roth_1.Positivity_1.positivity_stable_or_oscillating,
    @w_arith.Roth_1.Positivity_1.positivity_tame,
    @w_arith.Roth_1.Positivity_1.positivity_simple_dominant,
    @w_arith.Roth_1.Positivity_1.positivity_order_five,
    @w_arith.Roth_1.Positivity_1.list_recurrence_dominant_degree_zero,
    @w_arith.Roth_1.Positivity_1.exists_simple_positivity_decider,
    @w_arith.Roth_1.Positivity_1.exists_simple_eventual_positivity_decider⟩

theorem SkolemPositivityProof.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @w_arith.Roth_1.Subspace_1.positivitySimple_1) :=
  rfl

theorem SkolemPositivityProof.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @w_arith.Roth_1.Subspace_1.positivitySimple_1 :=
  SkolemPositivityProof.row.mp (Exists.elim h.1 fun f hf =>
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)
