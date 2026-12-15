import P.SmoothTransitionChainRule_M87777
import P.AdmissibleVertexLabels_M47063
import P.SmallIntegralBasis_M83699

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 MetricCone NumberField Module translated_modular_norm

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* witt_vector_ring P

def Pair.exists_residue_specialization {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* prime_field_alg_closure π.1 := WittVector.constantCoeff.comp π.2

def prime_splitting_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* witt_vector_ring P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* witt_vector_ring P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* witt_vector_ring P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def dense_rational_place_system_condition (A : DenseRationalPlaceSystem) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (prime_field_alg_closure P)) (S : A.M.Sub ι),
    Fin_101.eta_100 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      Fin_101.eta_100 (M := (A.res P).M) ((A.red P S).map t)

def local_submodule_condition_1 : Prop := Nonempty DenseRationalPlaceSystem → ∃ A : DenseRationalPlaceSystem, dense_rational_place_system_condition A

abbrev integer_matrix_to_field {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure PrimeLocalModels (A : DenseRationalPlaceSystem) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends NormalizedMeasureAction 𝔽 where
  pl : Nat.Primes → Place_1 (M.Sub Unit)
  pointwise_refl : ∀ ℓ, (pl ℓ).B = Set.univ
  exists_monic_annihilator_of_commute : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    int_102.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) S
  disjoint_average_norm_dist_bounds : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toint_102.Sub ι
  pointwise_eq : ∀ ℓ S, disjoint_average_norm_dist_bounds ℓ S = (pl ℓ).disjoint_average_norm_dist_bounds S
  prime_congruence_1 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.PrincipalPartBasis (disjoint_average_norm_dist_bounds ℓ S) ∧ (pl ℓ).T.exi_111 (disjoint_average_norm_dist_bounds ℓ S) = Fin_101.eta_100 S
  prime_comparison_eq : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds ℓ (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (disjoint_average_norm_dist_bounds ℓ S).sum_index_submodule (disjoint_average_norm_dist_bounds ℓ S')
  local_lattice_map_eq_inf : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds ℓ (S ⊓ S'.exi_108 (cast_int_matrix 𝔽 t)) = disjoint_average_norm_dist_bounds ℓ S ⊓ (disjoint_average_norm_dist_bounds ℓ S').exi_108 t
  exists_universal_polynomial_system : ∀ ℓ, (pl ℓ).T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)
  finite_set_identity_at_prime : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (exists_universal_polynomial_system ℓ).app g (disjoint_average_norm_dist_bounds ℓ S) = disjoint_average_norm_dist_bounds ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toint_102.Sub ι → (pl ℓ).T.toint_102.Sub κ
  matrix_identity_at_prime : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (cast_int_matrix (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  matrix_bound : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (disjoint_average_norm_dist_bounds ℓ S) ≤ disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t))
  scalar_test_bound : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (disjoint_average_norm_dist_bounds ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * Fin_101.eta_100 S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  eventually_exists_bounded_ratio_multiplier_1 : ∀ π {ι} [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := (A.res π.1).M) (red π S) = Fin_101.eta_100 S
  specialize_action : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  scalar_extension_subspace_comparison : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (red π S).sum_index_submodule (red π S')
  prime_family_compatibility : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.exists_residue_specialization) ≤ red π (S.map (integer_matrix_to_field t))
  relation_bound_map_int_matrix : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_ring P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (cast_int_matrix 𝔽 t))) ((red ⟨P, τ⟩ S).map (cast_int_matrix _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (disjoint_average_norm_dist_bounds P (S.map (cast_int_matrix 𝔽 t))) ((disjoint_average_norm_dist_bounds P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  prime_parameter_eq : ∀ U, Fin_101.eta_100 (ext U) = Fin_101.eta_100 U
  ext_top : ext ⊤ = ⊤
  unit_differential_membership : ∀ U, A.GeneratedSublattice U → toNormalizedMeasureAction.GeneratedSublattice (ext U)
  prime_set_condition : ∀ π U, red π (ext U) = A.red π.1 U

namespace PrimeLocalModels
variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] (B : PrimeLocalModels A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_matrix_error (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ (S.map (cast_int_matrix F t))) ((B.disjoint_average_norm_dist_bounds ℓ S).map t)
def matrix_subspace_measure (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.local_matrix_error ℓ t S
def local_component_lifting (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.local_matrix_error ℓ t S).toReal
theorem reduction_top (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CompleteValuedLattice.eq_top_of_le_val (L := (A.res π.1).M.Sub Unit) (((B.eventually_exists_bounded_ratio_multiplier_1 π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def map_105 (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  Mri_100.ultraproduct_order_hom_transfer (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.eventually_exists_bounded_ratio_multiplier_1 π) (B.reduction_top π) y
def extend_derivation_fraction_field (y : A.M.F) : B.M.F := Mri_100.ultraproduct_order_hom_transfer (L' := B.M.Sub Unit) B.ext B.prime_parameter_eq B.ext_top y
def type_a_weight_parity_condition (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toNormalizedMeasureAction.GeneratedSublattice (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toCommensurableSublatticeFamily.X
instance (ℓ : Nat.Primes) : MulAction (configuration_permutation_subgroup prime_measure_index) (B.X ℓ) := (B.exists_universal_polynomial_system ℓ).weight_space_action
instance (ℓ : Nat.Primes) : IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) (B.X ℓ) := ⟨(B.exists_universal_polynomial_system ℓ).isometry_action⟩
abbrev exists_bounded_metric_extension (g : configuration_permutation_subgroup prime_measure_index) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def prime_local_discrepancy (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (B.disjoint_average_norm_dist_bounds ℓ S ⊔ B.disjoint_average_norm_dist_bounds ℓ S')).toReal
def exists_padic_embedding (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.prime_local_discrepancy ℓ S S'
def prime_local_pairing (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.exists_padic_embedding S S' - Real.log q * B.prime_local_discrepancy q S S'
def homogeneous_gradient_estimate (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.disjoint_average_norm_dist_bounds ℓ (y.step a ⊓ z.step (c - a)))).toReal
def local_subspace_mass (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds ℓ S) n.pt.1
def prime_submodule_distance (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U) (B.disjoint_average_norm_dist_bounds ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def prime_pair_weight_2 (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.prime_submodule_distance ℓ a U U'
def prime_place_weight (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation
structure IntegralUnimodularTuple (k : ℕ) extends weighted_atlas_transform.Data_1 B.M k where
  exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = cast_int_matrix F (exists_factorial_unit_threshold_of_std v)
  one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1
  fin : ∀ v, B.type_a_weight_parity_condition (z v)
  H : ℕ
  bound : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ H
def IntegralUnimodularTuple.IsValuationRingSpecialization {B : PrimeLocalModels A F} {k} (E : B.IntegralUnimodularTuple k) (π : Pair F) (E' : weighted_atlas_transform.Data_1 (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = cast_int_matrix _ (E.exists_factorial_unit_threshold_of_std v)) ∧ (∀ v, E'.z v = B.map_105 π (E.z v)) ∧ E'.R = E.R
end PrimeLocalModels

def prime_integral_weight {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  log_residue_norm a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def number_field_prime_constant (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F

structure LocalModelDegree {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {F : Type} [Field F] [NumberField F] (B : PrimeLocalModels A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.GeneratedSublattice S → B.matrix_subspace_measure t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.GeneratedSublattice S → deg S ≤ 0
  sum_index_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.GeneratedSublattice S → B.GeneratedSublattice S' →
    deg (S.sum_index_submodule S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.GeneratedSublattice S →
    deg (S.map (reindexing_matrix F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.GeneratedSublattice S → deg ((B.act.hom g).app ι S) = deg S
  prime_degree_bounds_map_cast_int_matrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.GeneratedSublattice S → Function.Injective g.mulVec →
    deg S + B.local_component_lifting g S - Fin_101.eta_100 S * Real.log (valued_linear_size g) - integer_matrix_height g ≤ deg (S.map (cast_int_matrix F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.GeneratedSublattice S →
    deg S + B.local_component_lifting (left_projection_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.exi_108 (cast_int_matrix F (inr_matrix ι κ)) : B.M.Sub κ) + deg (S.map (cast_int_matrix F (left_projection_matrix ι κ)) : B.M.Sub ι)
  generated_sublattice_map_bound : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.GeneratedSublattice S → Function.Injective g.mulVec →
    (∀ k i, lie_hom_of_commutator (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + number_field_prime_constant F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (integer_matrix_to_field g) : B.M.Sub ι)
  degree_ext_eq : ∀ U, A.GeneratedSublattice U → deg (B.ext U) = d.deg U

def prime_ramification_condition_1 : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (F : Type) [Field F] [NumberField F], dense_rational_place_system_condition A →
  ∃ B : PrimeLocalModels A F, Nonempty (LocalModelDegree d B)

end w_arith.AllDegreesForm_1
