module
public import P.RatFuncDerivation_M77348

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module

structure ResidueFieldSpecialization (k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type) [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility]
    [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility] where
  W : ValuationSubring L
  prime_power_coordinate_hom : W →+* ArithmeticCompatibility
  integer_to_subring : W.comap (algebraMap k L) →+* analytic_growth_bound_of_local_estimates
  surjective_of_det_one : Function.Surjective prime_power_coordinate_hom
  valuation_compatibility_1 : ∀ f : W, prime_power_coordinate_hom f = 0 ↔ W.valuation (f : L) < 1
  intermediate_field_compatibility_2 : Function.Surjective integer_to_subring
  valuation_compatibility_eq : ∀ a : W.comap (algebraMap k L),
    prime_power_coordinate_hom ⟨algebraMap k L a, a.2⟩ = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (integer_to_subring a)

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  (R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility)

abbrev base_valuation_subring : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev induced_real_valuation : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def exists_surjective_residue_map_1 (f : L) : ArithmeticCompatibility := if h : f ∈ R.W then R.prime_power_coordinate_hom ⟨f, h⟩ else 0

open Classical in
def constant_growth_data (a : k) : analytic_growth_bound_of_local_estimates := if h : a ∈ R.base_valuation_subring then R.integer_to_subring ⟨a, h⟩ else 0

def arithmetic_submodule (E : Submodule k L) : Submodule analytic_growth_bound_of_local_estimates ArithmeticCompatibility := Submodule.span analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 '' (E : Set L))

structure DegreePreservingParameter (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)
  finrank_eq : finrank analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ ArithmeticCompatibility = finrank k⟮x⟯ L

structure PointTransferHypotheses : Prop where
  exists_dedekind_data : ∃ x, R.DegreePreservingParameter x
  integral_basis_comparison : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility

structure ResidueFieldGeneration (K : Type) [Field K] [Algebra K L] : Prop where
  exists_dedekind_data : ∃ x : K, R.DegreePreservingParameter (algebraMap K L x)
  integral_basis_comparison : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility
  adjoin_eq_top_of_consecutive_orders : adjoin analytic_growth_bound_of_local_estimates (Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)) = ⊤

def height_one_prime_extension_condition {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure ResidueIndependentFamily {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent analytic_growth_bound_of_local_estimates fun i => R.exists_surjective_residue_map_1 (u i)

structure IntegralDifferentialBasis {ι : Type} (x : L) (y : ι → L) : Prop where
  dedekind_data_2 : R.DegreePreservingParameter x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j)
  span_eq_top : Submodule.span analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ (Set.range fun j => R.exists_surjective_residue_map_1 (y j)) = ⊤

structure SeparatingIntegralElement (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : valuation_tuple_condition k z
  residue_valuation_bound : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z)
  derivation_mem : ∀ f ∈ R.W, rat_func_derivation k z f ∈ R.W
  residue_map_derivation : ∀ f ∈ R.W, R.exists_surjective_residue_map_1 (rat_func_derivation k z f) = rat_func_derivation analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z) (R.exists_surjective_residue_map_1 f)

def specialization_place_condition (sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility) : Prop :=
  ∀ D : Isr_100 k L, ∀ f ∈ galois_double_theta_translate D, R.exists_surjective_residue_map_1 f ∈ galois_double_theta_translate (D.mapDomain sp)

end ResidueFieldSpecialization

def prime_field_compatibility {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type) (_ : Field analytic_growth_bound_of_local_estimates) (_ : Field ArithmeticCompatibility) (_ : Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility) (_ : IsAlgClosed analytic_growth_bound_of_local_estimates) (_ : Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility)
    (R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility), R.height_one_prime_extension_condition l ∧ R.ResidueFieldGeneration K

end w_arith.scalar_extension_condition_1
