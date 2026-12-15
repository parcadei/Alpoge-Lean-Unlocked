module
public import P.ExistsUniformAdjointResidualBound_M22030

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev toPol_101 {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure PrimeIdealModel (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : Fin_101.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  pairing_singleton_eq_integral : M.paired_integrals_eq_diagonal = 1
  T : Closed_1
  relative_submodule_measure_3 : RelativeSubmoduleMeasure.{0} O
  iso : ∀ (κ : Type) [Fintype κ], relative_submodule_measure_3.toint_102.Sub κ ≃o T.Sub κ
  rel_iso : ∀ {κ : Type} [Fintype κ] (A B : relative_submodule_measure_3.toint_102.Sub κ), T.rel (iso κ A) (iso κ B) = relative_submodule_measure_3.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : relative_submodule_measure_3.toint_102.Sub κ),
    iso κ' (A.map (toPol_101 t)) = (iso κ A).map t
  integer_matrix_compat : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    iso κ (B.exi_108 (toPol_101 t)) = (iso κ' B).exi_108 t
  subobject_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : relative_submodule_measure_3.toint_102.Sub κ) (B : relative_submodule_measure_3.toint_102.Sub κ'),
    iso (κ ⊕ κ') (A.sum_index_submodule B) = (iso κ A).sum_index_submodule (iso κ' B)
  matrix_class_compat : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  matrix_compatibility_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').exi_108 t) ∈ T.C κ
  iterated_derivation_mem_pow_1 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.exists_uniform_valuation_bound_of_is_algebraic r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.exists_uniform_valuation_bound_of_is_algebraic r S)).map t)
  matrix_action_condition : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.exists_uniform_valuation_bound_of_is_algebraic r (S ⊓ iso κ (((iso κ').symm S').exi_108 t)) =
      T.exists_uniform_valuation_bound_of_is_algebraic r S ⊓ iso κ (((iso κ').symm (T.exists_uniform_valuation_bound_of_is_algebraic r S')).exi_108 t)
  matrix_action_1 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  sub_residue_mem_next : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_prime_eq_one : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.exists_uniform_valuation_bound_of_is_algebraic (val a : ℝ) S
  disjoint_average_norm_dist_bounds : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  prime_congruence_1 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S) ∧ T.exi_111 (disjoint_average_norm_dist_bounds S) = Fin_101.eta_100 S
  prime_comparison_eq : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    disjoint_average_norm_dist_bounds (S.sum_index_submodule S' : M.Sub (κ ⊕ κ')) = (disjoint_average_norm_dist_bounds S).sum_index_submodule (disjoint_average_norm_dist_bounds S')
  local_lattice_map_eq_inf : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    disjoint_average_norm_dist_bounds (S ⊓ S'.exi_108 (toF t)) = disjoint_average_norm_dist_bounds S ⊓ iso κ (((iso κ').symm (disjoint_average_norm_dist_bounds S')).exi_108 t)
  local_subspace_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (disjoint_average_norm_dist_bounds S)).map t) ≤ disjoint_average_norm_dist_bounds (S.map (toF t))

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def frobenius_descent_of_stable (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def eventually_distance_bound_of_rationality (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).exi_108 t)

def exists_alg_closed_valuation_extension : Place_1 (M.Sub Unit) :=
  Place_1.place_of_closed_set B.T B.pairing_singleton_eq_integral B.disjoint_average_norm_dist_bounds (fun S => (B.prime_congruence_1 S).1) (fun S => (B.prime_congruence_1 S).2)

def local_component_lifting (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.disjoint_average_norm_dist_bounds (S.map (toF t))) (B.frobenius_descent_of_stable t (B.disjoint_average_norm_dist_bounds S))

def prime_local_discrepancy (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.disjoint_average_norm_dist_bounds (S ⊔ S')) (B.disjoint_average_norm_dist_bounds S ⊔ B.disjoint_average_norm_dist_bounds S')

end PrimeIdealModel

structure GradedCoefficientSystem {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : Fin_101.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) (ι : O →+* prime_field_alg_closure P)
    (R : Fin_101.{0} (prime_field_alg_closure P)) where
  ker : RingHom.ker ι = 𝔓
  diagonal_eq_one_1 : R.paired_integrals_eq_diagonal = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toint_102.Sub κ
  eventually_exists_bounded_ratio_multiplier_1 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), Fin_101.eta_100 (M := R) (red S) = Fin_101.eta_100 S
  red_top : red (⊤ : M.Sub Unit) = ⊤
  scalar_extension_subspace_comparison : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.sum_index_submodule S' : M.Sub (κ ⊕ κ')) = (red S).sum_index_submodule (red S')
  relation_bound_map_int_matrix : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  integral_matrix_action : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.local_component_lifting t S
  matrix_submodule_compatibility_3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    Fin_101.eta_100 (M := R) ((red S).map (t.map ι)) = B.T.exi_111 (B.frobenius_descent_of_stable t (B.disjoint_average_norm_dist_bounds S))

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

def map_105 (y : M.F) : R.F := Mri_100.ultraproduct_order_hom_transfer (Z.red (κ := Unit)) (fun S => Z.eventually_exists_bounded_ratio_multiplier_1 S) Z.red_top y

end GradedCoefficientSystem

end com_125.Field
