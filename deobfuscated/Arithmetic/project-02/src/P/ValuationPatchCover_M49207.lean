import P.DistLeOfRareResidueError_M67198

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

def number_field_height_constant (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def fractional_ideal_approximation {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def simultaneous_fractional_ideal_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), fractional_ideal_approximation x ε I ∧ fractional_ideal_approximation x ε I'

def integral_local_model_condition : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → lattice_vector_condition (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def ring_of_integers_pair_basis_condition {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def integral_basis_for_product_of_integers : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ring_of_integers_pair_basis_condition e

section Laws
variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F]

structure IntegralBasisLocalModel {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : PrimeLocalModels A F) extends IntegralBasisRealization (ω := ω) B where
  pow : ∀ ℓ, SubobjectReindexing (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  prime_family_eq : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.disjoint_average_norm_dist_bounds ℓ S) = A.disjoint_average_norm_dist_bounds ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (exists_lift_of_reduction ω t)

namespace PrimeLocalModels
variable (B : PrimeLocalModels A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_matrix_mass (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t))) (B.op ℓ t (B.disjoint_average_norm_dist_bounds ℓ S))
def ValuationPatchCover (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end PrimeLocalModels

structure LocalMatrixContraction (B : PrimeLocalModels A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  matrix_sum_identity : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.ValuationPatchCover ℓ n → B.local_subspace_mass ℓ (S.map (integer_matrix_to_field t) : B.M.Sub ι) n = B.local_subspace_mass ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.type_a_weight_parity_condition y → B.ValuationPatchCover ℓ ((B.pl ℓ).exists_fixed_tripotent_of_idempotent y)

def local_model_degree_condition {d : SubspaceDegree A} {B : PrimeLocalModels A F} (dg : LocalModelDegree d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.GeneratedSublattice S →
    0 ≤ c → (∀ k i, lie_hom_of_commutator (t k i) ≤ c) → (∀ ℓ, B.local_matrix_mass ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (integer_matrix_to_field t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.local_matrix_mass ℓ t S).toReal ≤ Fin_101.eta_100 (S.map (integer_matrix_to_field t) : B.M.Sub κ) * (c + number_field_height_constant F) +
      2 * (scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def contracting_local_model_degree_condition : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (F : Type) [Field F] [NumberField F], dense_rational_place_system_condition A →
  ∃ (B : PrimeLocalModels A F) (dg : LocalModelDegree d B), LocalMatrixContraction B ∧ local_model_degree_condition dg

def integral_local_model_of_linear_independence : Prop := number_field_linear_independence_condition → linear_span_condition → linear_independence_condition_1 → linear_independence_hypothesis →
  integral_local_model_condition
def integer_ring_height_condition : Prop := simultaneous_fractional_ideal_approximation → integral_local_model_condition → integral_basis_for_product_of_integers
def ring_of_integers_condition : Prop := exists_subobject_reindexing_1 → prime_local_field_condition → scalar_extension_principle fun {A} {𝔽} _ _ {ω} E => E.ProjectiveModelCriteria →
  (E.subobject_predicate_condition fun _ _ _ => True) → E.number_field_prime_condition_33 → E.prime_distribution_condition_1 → E.measure_extension_condition →
  ∃ B : PrimeLocalModels A 𝔽, Nonempty (IntegralBasisLocalModel (ω := ω) B)
def valuation_patch_integral_extension_condition : Prop := ∀ (A : DenseRationalPlaceSystem) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : PrimeLocalModels A F), IntegralBasisLocalModel (ω := ω) B → LocalMatrixContraction B
def number_field_integrality_condition_1 : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : PrimeLocalModels A F), ring_of_integers_pair_basis_condition e → IntegralBasisLocalModel (ω := ω) B → ∃ dg : LocalModelDegree d B, local_model_degree_condition dg

theorem prime_derivative_relations (energy_gap_le_perturbed_norm_sq : integral_basis_for_product_of_integers) (power : exists_subobject_reindexing_1) (act : prime_local_field_condition) (der_100 : number_field_prime_condition_48)
    (differential_height_data_of_coordinates_2 : number_field_prime_condition_17) (char : character_eq_mul_log_residue_norm) (prime : residue_error_number_field_prime_condition) (differential_membership_iff : number_field_prime_bounds) (ope_100 : prime_distribution_condition_11)
    (uniform_bound_self_adjoint_integral_matrix : scalar_stability) (partial_derivative_relations : prime_arithmetic_condition_1) (rw : prime_ideal_condition_4) (derivation_residue_set : subspace_invariance) (powers : ring_of_integers_condition)
    (h_arg_9197 : valuation_patch_integral_extension_condition) (degree : number_field_integrality_condition_1) : contracting_local_model_degree_condition := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := differential_height_data_of_coordinates_2 der_100 A.toNormalizedMeasureAction F ω
  have index := uniform_bound_self_adjoint_integral_matrix differential_membership_iff (ope_100 char differential_membership_iff)
  obtain ⟨B, ⟨valuation_extension_data_2⟩⟩ := powers power act A F ω E (differential_membership_iff A F ω E) (index A F ω E) (partial_derivative_relations prime index A F ω E frob)
    (rw A F ω E) (derivation_residue_set prime A F ω E)
  obtain ⟨e, he⟩ := energy_gap_le_perturbed_norm_sq F
  obtain ⟨dg, con_105⟩ := degree A d F ω e B he valuation_extension_data_2
  exact ⟨B, dg, h_arg_9197 A F ω B valuation_extension_data_2, con_105⟩

end w_arith.AllDegreesForm_1
