module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace com_125.Field
open Ari_102

def UniformTestBounds {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : DenseRationalPlaceSystem)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (derivation_frame_base_change b (a • (1 : Matrix κ κ L))) ≤ S

abbrev PadicComplexValuation (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // Num_100 L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [specialize_bivariate_coeffs_2 : Fintype D]
  [cartan_type_d_apply : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : DenseRationalPlaceSystem
  deg : SubspaceDegree A
  exists_bihomogeneous_coordinates : deg.UniformBoxBounds 2000
  exact : prime_component_map_sup A
  frob : dense_rational_place_system_condition A
  W : NormalizedMeasureAction L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  rank_map_eq_card_mul : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), Fin_101.eta_100 (e κ S) = Fintype.card D * Fin_101.eta_100 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (derivation_frame_base_change b t)
  matrix_subspace_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.exi_108 t) = (e κ' S).exi_108 (derivation_frame_base_change b t)
  exists_preimage_of_test_bounds : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), UniformTestBounds b A S → ∃ S', e κ S' = S
  eqv_mul_vec : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  ext_of_sum_coordinates : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = int_102.Sub.wei_100 fun _ : D => U
  step_eq_ext : ∀ (x : configuration_space prime_measure_index) (a : ℝ), x.EventualResidueModel → (W.F x).step a = ext Unit ((A.F x).step a)
  generated_sublattice_restrict_scalars : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.GeneratedSublattice S → A.GeneratedSublattice (e κ S)
  generated_sublattice_ext : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.GeneratedSublattice U → W.GeneratedSublattice (ext κ U)
  exists_independent_descent : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  integer_ring_compatibility : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (exists_independent_descent σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.local_matrix_error ℓ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S)
  specialize_action : ∀ (P : Nat.Primes), Num_100 L P → ∀ (ι : 𝓞 L →+* prime_field_alg_closure P) (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (basis_image_matrix ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (basis_image_matrix ω ι κ))
  scalar_extension_subspace_comparison : ∀ (P : Nat.Primes), Num_100 L P → ∀ (ι : 𝓞 L →+* prime_field_alg_closure P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.sum_index_submodule S'))).map (basis_image_matrix ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (basis_image_matrix ω ι κ)).sum_index_submodule ((A.red P (e κ' S')).map (basis_image_matrix ω ι κ'))
  relation_bound_map_int_matrix : ∀ (P : Nat.Primes), Num_100 L P → ∀ (ι : 𝓞 L →+* prime_field_alg_closure P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (basis_image_matrix ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (basis_image_matrix ω ι κ')
  prime_set_condition : ∀ (P : Nat.Primes), Num_100 L P → ∀ (ι : 𝓞 L →+* prime_field_alg_closure P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (basis_image_matrix ω ι Unit) = A.red P U

attribute [instance] Ext.specialize_bivariate_coeffs_2 Ext.cartan_type_d_apply

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def finite_model_statistic {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def type_a_weight_parity_condition (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.GeneratedSublattice (y.step a)

def log_place_weight (p : PadicComplexValuation L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure MaskedCoefficientBounds (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  eval_sum_elim_eq_algebra_map_mul : ∀ p : PadicComplexValuation L, PrimeIdealModel L (𝓞 L) W.M p.1.P p.1.pol_102
  res : ∀ p : PadicComplexValuation L, GradedCoefficientSystem (eval_sum_elim_eq_algebra_map_mul p) p.1.ι (A.res p.1.P).M
  residue_specialization_of_le : ∀ (p : PadicComplexValuation L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (basis_image_matrix ω p.1.ι κ)
  exists_universal_polynomial_system : ∀ p : PadicComplexValuation L, (eval_sum_elim_eq_algebra_map_mul p).T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)
  average_equivariant : ∀ (p : PadicComplexValuation L) (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (exists_universal_polynomial_system p).app g ((eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds S) = (eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds ((W.act.hom g).app κ S)
  admissible_action_comparison : ∀ (p : PadicComplexValuation L) (g : configuration_permutation_subgroup prime_measure_index) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (eval_sum_elim_eq_algebra_map_mul p).T.C κ, (exists_universal_polynomial_system p).app g ((eval_sum_elim_eq_algebra_map_mul p).frobenius_descent_of_stable t S) = (eval_sum_elim_eq_algebra_map_mul p).frobenius_descent_of_stable t ((exists_universal_polynomial_system p).app g S)
  galois_compatibility_3 : ∀ (p : PadicComplexValuation L), ∀ U ∈ W.arithmetic_bounds_of_common_scale, ∀ U' ∈ W.arithmetic_bounds_of_common_scale, (eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds (U ⊔ U') = (eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds U ⊔ (eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds U'
  lift_eq_sum_outer_products : ∀ (P : Nat.Primes) (s : Finset (PadicComplexValuation L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (eval_sum_elim_eq_algebra_map_mul p).local_component_lifting t S ≤ A.local_matrix_error P (derivation_frame_base_change ω t) (e κ S)

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def exists_alg_closed_valuation_extension (p : PadicComplexValuation L) : Place_1 (h.W.M.Sub Unit) := (h.eval_sum_elim_eq_algebra_map_mul p).exists_alg_closed_valuation_extension

def map_105 (p : PadicComplexValuation L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).map_105 y

end MaskedCoefficientBounds

end com_125.Field
