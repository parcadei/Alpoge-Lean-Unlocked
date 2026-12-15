import P.GaloisTowerModuleRelation_M05175
import P.CharacterInvarianceConditionHolds_M58902
import P.ErhDirichletSeriesCondition_M73338
import P.ExistsHeightOneFactor_M30947
import P.ArithmeticPlaceHypotheses_M26845

namespace ExtendedRiemannHypothesis_1.NumberFieldHeightOnePrimes

open NumberField IsDedekindDomain

theorem proved_ExtendedRiemannHypothesis_Statement : Statement_3 :=
  statement_of_dedekind_zeta_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 com_125.dedekind_zeta_condition

theorem prime_ideal_condition_holds_3 : prime_ideal_condition_11 :=
  prime_ideal_condition_of_dedekind_zeta character_invariance_condition_holds Deduction_1.Moc_101.extended_rh_dirichlet_series_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 Deduction_1.Moc_101.erh_dirichlet_series_condition
    com_125.dedekind_zeta_condition

theorem galois_representation_at_height_one_primes (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, local_representation_factor_condition ρ v P :=
  fun v => FiniteModularConfigurations.exists_height_one_factor ρ v

end ExtendedRiemannHypothesis_1.NumberFieldHeightOnePrimes
