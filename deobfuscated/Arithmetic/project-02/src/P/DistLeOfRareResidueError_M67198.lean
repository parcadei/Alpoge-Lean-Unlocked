import P.ExistsResidueSpecialization_M69616

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

def exists_lift_of_reduction {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def matrix_tensor_identity {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure SubobjectReindexing (T T' : Closed_1) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (matrix_tensor_identity n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.exi_108 t) = (e κ S).exi_108 (matrix_tensor_identity n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  exists_uniform_valuation_bound_of_is_algebraic : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.exists_uniform_valuation_bound_of_is_algebraic t S) = T.exists_uniform_valuation_bound_of_is_algebraic t (e ι S)

def exists_subobject_reindexing_1 : Prop := ∀ (T : Closed_1) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : Closed_1, Nonempty (SubobjectReindexing T T' n)

def prime_local_field_condition : Prop := ∀ (T T' : Closed_1) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : SubobjectReindexing T T' n)
  (a : T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)), ∃ a' : T'.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure RestrictionOfScalarsMeasure {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : Fin_101.{0} ℚ)
    (N : Fin_101.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  eta_100 : ∀ {ι} [Fintype ι] (S : N.Sub ι), Fin_101.eta_100 (e ι S) = Fintype.card n * Fin_101.eta_100 S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (exists_lift_of_reduction b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.exi_108 t) = (e κ S).exi_108 (exists_lift_of_reduction b t)
  exists_theta_mem_mul_with_smul_identity : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def number_field_prime_condition_48 : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : Fin_101.{0} ℚ), ∃ N : Fin_101.{0} 𝔽, Nonempty (RestrictionOfScalarsMeasure b M N)

structure NumberFieldScalarExtension (A : NormalizedMeasureAction ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : NormalizedMeasureAction 𝔽
  st : RestrictionOfScalarsMeasure b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  ext_of_sum_coordinates : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = int_102.Sub.wei_100 fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def number_field_prime_condition_17 : Prop := number_field_prime_condition_48 → ∀ (A : NormalizedMeasureAction ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (NumberFieldScalarExtension A 𝔽 ω)

section ModelLiftingPrinciples
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω)

def NumberFieldScalarExtension.ProjectiveModelCriteria : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.GeneratedSublattice S → A.GeneratedSublattice (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.GeneratedSublattice U → E.B.GeneratedSublattice (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε

def NumberFieldScalarExtension.subobject_predicate_condition (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.local_matrix_error ℓ (exists_lift_of_reduction ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fin_101.eta_100 S)

def residue_basis_matrix (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (prime_field_alg_closure π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.exists_residue_specialization (ω i.2) else 0

def NumberFieldScalarExtension.dist_le_of_rare_residue_error (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (residue_basis_matrix ω π ι)

def NumberFieldScalarExtension.number_field_prime_condition_33 : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  Fin_101.eta_100 (M := (A.res π.1).M) (E.dist_le_of_rare_residue_error π S) = Fin_101.eta_100 S

def NumberFieldScalarExtension.prime_distribution_condition_1 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.dist_le_of_rare_residue_error π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.dist_le_of_rare_residue_error π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.dist_le_of_rare_residue_error π (S.sum_index_submodule S' : E.B.M.Sub (ι ⊕ κ)) = (E.dist_le_of_rare_residue_error π S).sum_index_submodule (E.dist_le_of_rare_residue_error π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.dist_le_of_rare_residue_error π S).map (t.map π.exists_residue_specialization) ≤ E.dist_le_of_rare_residue_error π (S.map (integer_matrix_to_field t))) ∧
  ∀ U, E.dist_le_of_rare_residue_error π (E.ext Unit U) = A.red π.1 U

def NumberFieldScalarExtension.measure_extension_condition : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_ring P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.dist_le_of_rare_residue_error ⟨P, τ⟩ (S.map (cast_int_matrix 𝔽 t))) ((E.dist_le_of_rare_residue_error ⟨P, τ⟩ S).map (cast_int_matrix _ t)) ≤
      A.local_matrix_error P (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end ModelLiftingPrinciples

def scalar_extension_principle (Q : ∀ {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω → Prop) : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω), Q E

def character_eq_mul_log_residue_norm : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * lie_hom_of_commutator a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * derivation_finset_prod q) → ∀ a, a ≠ 0 → χ a = c * log_residue_norm a

def residue_error_number_field_prime_condition : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* witt_vector_ring P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.exists_residue_specialization ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* witt_vector_ring P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def exists_witt_lift_of_residue_map : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* prime_field_alg_closure P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* witt_vector_ring P, Pair.exists_residue_specialization ⟨P, τ⟩ = ψ

def number_field_prime_condition_20 : Prop := residue_error_number_field_prime_condition → exists_witt_lift_of_residue_map → prime_splitting_condition_1
def number_field_prime_bounds : Prop := scalar_extension_principle fun E => E.ProjectiveModelCriteria
def prime_distribution_condition_11 : Prop := character_eq_mul_log_residue_norm → number_field_prime_bounds → scalar_extension_principle fun E => E.subobject_predicate_condition fun _ _ S => E.B.GeneratedSublattice S
def scalar_stability : Prop := number_field_prime_bounds → (scalar_extension_principle fun E => E.subobject_predicate_condition fun _ _ S => E.B.GeneratedSublattice S) →
  scalar_extension_principle fun E => E.subobject_predicate_condition fun _ _ _ => True
def prime_arithmetic_condition_1 : Prop := residue_error_number_field_prime_condition → (scalar_extension_principle fun E => E.subobject_predicate_condition fun _ _ _ => True) →
  scalar_extension_principle fun {A} _ _ _ _ E => dense_rational_place_system_condition A → E.number_field_prime_condition_33
def prime_ideal_condition_4 : Prop := scalar_extension_principle fun E => E.prime_distribution_condition_1
def subspace_invariance : Prop := residue_error_number_field_prime_condition → scalar_extension_principle fun E => E.measure_extension_condition

structure IntegralBasisRealization {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : PrimeLocalModels A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : RestrictionOfScalarsMeasure b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.GeneratedSublattice S → A.GeneratedSublattice (st.e ι S)
  ext_of_sum_coordinates : ∀ U, st.e Unit (B.ext U) = int_102.Sub.wei_100 fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.local_matrix_error ℓ t S = A.local_matrix_error ℓ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def exists_prime_models_with_integral_basis : Prop := exists_subobject_reindexing_1 → prime_local_field_condition → scalar_extension_principle fun {A} {𝔽} _ _ {ω} E => E.ProjectiveModelCriteria →
  (E.subobject_predicate_condition fun _ _ _ => True) → E.number_field_prime_condition_33 → E.prime_distribution_condition_1 → E.measure_extension_condition →
  ∃ B : PrimeLocalModels A 𝔽, Nonempty (IntegralBasisRealization (ω := ω) B)

def local_model_degree_of_integral_basis : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : PrimeLocalModels A 𝔽), SmallIntegralBasis 𝔽 ω → IntegralBasisRealization (ω := ω) B →
  Nonempty (LocalModelDegree d B)

theorem prime_condition_of_derivative_relations (basis : number_field_prime_condition_35) (power : exists_subobject_reindexing_1) (act : prime_local_field_condition) (der_100 : number_field_prime_condition_48)
    (differential_height_data_of_coordinates_2 : number_field_prime_condition_17) (char : character_eq_mul_log_residue_norm) (prime : residue_error_number_field_prime_condition) (differential_membership_iff : number_field_prime_bounds) (ope_100 : prime_distribution_condition_11)
    (uniform_bound_self_adjoint_integral_matrix : scalar_stability) (partial_derivative_relations : prime_arithmetic_condition_1) (rw : prime_ideal_condition_4) (derivation_residue_set : subspace_invariance) (arith : exists_prime_models_with_integral_basis)
    (degree : local_model_degree_of_integral_basis) : prime_ramification_condition_1 := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := differential_height_data_of_coordinates_2 der_100 A.toNormalizedMeasureAction 𝔽 ω
  have all := uniform_bound_self_adjoint_integral_matrix differential_membership_iff (ope_100 char differential_membership_iff)
  obtain ⟨B, ⟨valuation_extension_data_2⟩⟩ := arith power act A 𝔽 ω E (differential_membership_iff A 𝔽 ω E) (all A 𝔽 ω E) (partial_derivative_relations prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (derivation_residue_set prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good valuation_extension_data_2⟩

end w_arith.AllDegreesForm_1
