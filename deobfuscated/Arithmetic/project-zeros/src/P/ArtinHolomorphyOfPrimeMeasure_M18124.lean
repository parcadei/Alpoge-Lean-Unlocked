import P.GaloisPrimeWeightIntegral_M20676
import P.CharacterInvarianceConditionHolds_M58902
import P.ErhDirichletSeriesCondition_M73338

namespace ExtendedRiemannHypothesis_1.Classical

theorem statement_of_dedekind_zeta (h_loc_1282 : com_125.dedekind_zeta_condition_1) : Statement_3 :=
  statement_of_dedekind_zeta_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 h_loc_1282

theorem height_one_of_dedekind_zeta (h_loc_1282 : com_125.dedekind_zeta_condition_1) : prime_ideal_condition_11 :=
  prime_ideal_condition_of_dedekind_zeta character_invariance_condition_holds Deduction_1.Moc_101.extended_rh_dirichlet_series_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 Deduction_1.Moc_101.erh_dirichlet_series_condition h_loc_1282

theorem artin_holomorphy_of_prime_measure (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L)) :
    artin_holomorphy :=
  prime_measure_implication character_invariance_condition_holds Deduction_1.Moc_101.extended_rh_dirichlet_series_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 Deduction_1.Moc_101.erh_dirichlet_series_condition h_loc_1282 hQ

theorem dedekind_condition_of_prime_measure (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L)) :
    dedekind_number_field_condition_16 :=
  galois_prime_weight_integral character_invariance_condition_holds Deduction_1.Moc_101.extended_rh_dirichlet_series_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 Deduction_1.Moc_101.erh_dirichlet_series_condition h_loc_1282 hQ

theorem artin_condition_of_prime_measure (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L)) :
    artin_holomorphy_1 :=
  galois_integral_reduction character_invariance_condition_holds Deduction_1.Moc_101.extended_rh_dirichlet_series_condition Deduction_1.Moc_101.erh_dirichlet_series_condition_1 Deduction_1.Moc_101.erh_dirichlet_series_condition h_loc_1282 hQ

end ExtendedRiemannHypothesis_1.Classical
