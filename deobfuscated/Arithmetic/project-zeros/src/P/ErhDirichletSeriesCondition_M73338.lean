import Mathlib
import P.IdealCharacterData_M79029
import P.DirichletSeriesCondition_M84816
import P.ErhDirichletSeriesCondition_M14008
import P.ExtendedRhDirichletSeriesCondition_M54508
import P.ErhDirichletSeriesCondition_M38374

namespace Deduction_1.Moc_101

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def to_extended_ideal_character (c : Deduction_1.IdealCharacterData K) : ExtendedRiemannHypothesis_1.IdealCharacterData K where
  toFun := c.toFun
  modulus := c.modulus
  real_places := c.real_places
  modulus_ne_bot := c.modulus_ne_bot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def to_ideal_character_data (c : ExtendedRiemannHypothesis_1.IdealCharacterData K) : Deduction_1.IdealCharacterData K where
  toFun := c.toFun
  modulus := c.modulus
  real_places := c.real_places
  modulus_ne_bot := c.modulus_ne_bot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem erh_dirichlet_series_condition_1 : ExtendedRiemannHypothesis_1.dirichlet_series_condition := Deduction_1.erh_dirichlet_series_condition_1

theorem extended_rh_dirichlet_series_condition : ExtendedRiemannHypothesis_1.ideal_character_series_continuation :=
  fun K _ _ c => Deduction_1.extended_rh_dirichlet_series_condition K (to_ideal_character_data c)

theorem erh_dirichlet_series_condition : ExtendedRiemannHypothesis_1.dirichlet_series_condition_1 := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := Deduction_1.erh_dirichlet_series_condition K L ψ
  exact ⟨to_extended_ideal_character c, h1, h2⟩

end Deduction_1.Moc_101
