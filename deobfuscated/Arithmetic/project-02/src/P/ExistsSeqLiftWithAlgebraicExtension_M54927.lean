module
public import P.PrimeSetWeight_M11876
public import P.WeightedLatticeBasis_M44847
public import P.NormalizedSectionMembership_M83127

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField IsDedekindDomain Module has_bounded_polynomial_representation.V IntermediateFieldArithmetic

structure LocalFieldTower {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  constant_field : Type
  carrier_1 : Type
  [combined_polynomial_bound_1 : Field constant_field]
  [h_arg_8955 : Field carrier_1]
  [algebra : Algebra constant_field carrier_1]
  [isAlgClosed : IsAlgClosed constant_field]
  [fn : Mie_100 constant_field carrier_1]
  reduction : ResidueFieldSpecialization k L constant_field carrier_1
  liesOver : reduction.height_one_prime_extension_condition l
  good : reduction.ResidueFieldGeneration K
  coord : K
  isPrimitive : reduction.SeparatingIntegralElement (algebraMap K L coord)

attribute [instance] LocalFieldTower.combined_polynomial_bound_1 LocalFieldTower.h_arg_8955 LocalFieldTower.algebra LocalFieldTower.isAlgClosed LocalFieldTower.fn

def LocalFieldTower.dis_101 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : LocalFieldTower K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.NormalizedSectionMembership F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure ApproximateRootTranslations (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [h_arg_3570 : Field F]
  [numberField : NumberField F]
  [kappa3_1 : Field K]
  [h_arg_11151 : Field L]
  [h_arg_201 : Algebra F K]
  [h_arg_9312 : Algebra F L]
  [h_arg_772 : Algebra K L]
  [h_arg_13897 : Algebra (AlgebraicClosure F) L]
  [h_arg_13687 : IsScalarTower F K L]
  [h_arg_11841 : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : Mie_100 (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  integral_basis_comparison : prime_matrix_condition_of_siegel_geometry (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, LocalFieldTower K (AlgebraicClosure F) L l

attribute [instance] ApproximateRootTranslations.h_arg_3570 ApproximateRootTranslations.numberField ApproximateRootTranslations.kappa3_1 ApproximateRootTranslations.h_arg_11151 ApproximateRootTranslations.h_arg_201 ApproximateRootTranslations.h_arg_9312
  ApproximateRootTranslations.h_arg_772 ApproximateRootTranslations.h_arg_13897 ApproximateRootTranslations.h_arg_13687 ApproximateRootTranslations.h_arg_11841 ApproximateRootTranslations.isPushout ApproximateRootTranslations.fn

abbrev dimension_degree_bound (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace ApproximateRootTranslations

variable {g d : ℕ} (X : ApproximateRootTranslations g d)

abbrev exists_seq_lift_with_algebraic_extension : Type := AlgebraicClosure X.F

abbrev exists_etale_factorization_1 (n : ℕ) : Submodule X.F X.K := exists_polynomial_of_independent_ratios X.F X.exists_seq_lift_with_algebraic_extension X.L X.x n

abbrev dis_101 (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).dis_101 X.x n

abbrev size : ℝ := prime_set_weight X.F X.S

def dedekind_uniform_bound (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure BoundedSectionGenerators (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.exists_etale_factorization_1 4
  matrix_condition_4 : integral_structure_matrices X.F (8 * g - 8) e J

structure PrescribedLocalNorms (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K) : Prop extends X.BoundedSectionGenerators J e where
  valuation_eq_outside_set : ∀ l (hl : l ∉ X.S), integral_span_submodule l e = X.dis_101 l hl 4

def period_subring_compatibility (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (h_loc_24045 : Fin n' → ℝ),
    WeightedLatticeBasis (X.exists_etale_factorization_1 4) Λ N (Real.exp B) f lam ∧
    WeightedLatticeBasis (X.exists_etale_factorization_1 (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' h_loc_24045 ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.dis_101 l hl 4 ∧
      ∀ s ∈ X.dis_101 l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.exists_etale_factorization_1 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.exists_etale_factorization_1 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ h_loc_24045 a

end ApproximateRootTranslations

def number_ring_condition : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : ApproximateRootTranslations g d, X.dedekind_uniform_bound c →
    ∀ (J : ℝ) (e : Fin (dimension_degree_bound g d) → X.K), X.PrescribedLocalNorms J e → X.size ≤ ρ * J → X.period_subring_compatibility (δ * J)

end w_arith.scalar_extension_condition_1
