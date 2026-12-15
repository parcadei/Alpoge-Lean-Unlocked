import P.SmoothHomogeneousFamily_M18426
import P.PrimeIdealExtensionStep_M55885
import P.UniformCriterionOfNonvanishing_M94539
import P.FiniteExponentialBound_M68437
import P.IntegerTupleProbability_M40564

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

variable {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ]

structure ConfigurationTranslations (Z : σ → residue_measure) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → configuration_permutation_subgroup
  translation_eq_one_of_zero : ∀ v, N v = 0 → translation v = 1
  uniform_polynomial_criterion_of_ne : ∀ v, residue_family_comparison_1 (permute_configuration_1 (translation v) Z) (residue_pair_transform Z α γ 1 (N v)) π'
  integral_tuple_of_filtration : DenseRationalPlaceSystem.IntegralUnimodularTuple A k
  threshold_eq_extension_step : ∀ v, integral_tuple_of_filtration.exists_factorial_unit_threshold_of_std v = PrimeResidues_4.prime_ideal_extension_step (N v)
  point_eq_translation_smul : ∀ v, integral_tuple_of_filtration.z v = translation v • y
  r_eq_of_denominator_ne_zero : ∀ v, integral_tuple_of_filtration.R v = ρ
  bounded_weight_decomposition : integral_tuple_of_filtration.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace ConfigurationTranslations

variable {Z : σ → residue_measure} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : ConfigurationTranslations Z α γ y ρ k N H π')

def finsum_eq_finsum_fibers (s : ℤ × ℤ) : A.M.F := F.integral_tuple_of_filtration.exi_113 (eventually_bounded_family_relation_of_mem_adjoin s)

def BoundedAdjointLattice (_F : ConfigurationTranslations Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def prime_cutoff_weight (_F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) :
    ℝ :=
  k * d.D y + S.combined_degree_bound_4 * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end ConfigurationTranslations

omit [Fintype σ] in
private lemma residue_pair_transform_one_zero (Z : σ → residue_measure) (α γ : σ) : residue_pair_transform Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [residue_pair_transform]
  · simp [residue_pair_transform, Function.update_of_ne h]

def matrix_measure_condition_4 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    modular_profile_condition Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.type_a_weight_parity_condition y →
        weighted_atlas_transform.is_bounded_integral_filtration y ρ →
    Nonempty (ConfigurationTranslations Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem finite_measure_exponential_bound_1 : matrix_measure_condition_4 := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : configuration_permutation_subgroup, (N v = 0 → g = 1) ∧
      residue_family_comparison_1 (permute_configuration_1 g Z) (residue_pair_transform Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := permuted_measure_condition_holds Z _ z π _ hC
        (finite_exponential_bound_3 Z z π hC α γ hαγ (N v))
    have h_loc_15339 : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : residue_family_comparison_1 (permute_configuration_1 g Z) (residue_pair_transform Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right h_loc_15339 (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, residue_pair_transform_one_zero]
      change thi_100 (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [thi_100] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k :=
    { g := fun v => cast_int_matrix ℚ (PrimeResidues_4.prime_ideal_extension_step (N v))
      det := fun v => by simp [cast_int_matrix, Matrix.det_fin_two]
      exists_uniform_weight_relation := fun v w hvw e => hvw (hinj (by simpa [cast_int_matrix] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => RealScaleEstimates.bounded_filtration_permute (A := A.toNormalizedMeasureAction) hint (g v)
      exists_factorial_unit_threshold_of_std := fun v => PrimeResidues_4.prime_ideal_extension_step (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.aeval_preserves_congruence (g v)
      H := H
      bound := fun v => by
        unfold valued_linear_size
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimeResidues_4.prime_ideal_extension_step] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def matrix_measure_bound_4 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') (s : ℤ × ℤ), F.BoundedAdjointLattice s →
        F.integral_tuple_of_filtration.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin s)

theorem matrix_measure_bound_holds : matrix_measure_bound_4 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.integral_tuple_of_filtration.g v = cast_int_matrix ℚ (PrimeResidues_4.prime_ideal_extension_step (N v)) := by
    rw [F.integral_tuple_of_filtration.cast v, F.threshold_eq_extension_step v]
  change F.integral_tuple_of_filtration.polynomial_expression_bound_map_of_monomials v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [PrimeResidues_4.linear_fraction_pair_apply F.integral_tuple_of_filtration.toData_1 hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end ExplicitBounds_1.FiniteWeights_6
