module
public import P.WeightedFiberEstimate_M51880

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

structure NumberFieldScalarExtension (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : DenseRationalPlaceSystem) where
  W : NormalizedMeasureAction L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  rank_map_eq_card_mul : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), Fin_101.eta_100 (e κ S) = Fintype.card D * Fin_101.eta_100 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (derivation_frame_base_change b t)
  matrix_subspace_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.exi_108 t) = (e κ' S).exi_108 (derivation_frame_base_change b t)
  map_scalar_le_2 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), UniformTestBounds b A (e κ S)
  exists_preimage_of_test_bounds : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), UniformTestBounds b A S → ∃ S', e κ S' = S
  eqv_mul_vec : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  ext_of_sum_coordinates : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = int_102.Sub.wei_100 fun _ : D => U
  step_eq_ext : ∀ (x : configuration_space prime_measure_index) (a : ℝ), x.EventualResidueModel → (W.F x).step a = ext Unit ((A.F x).step a)

def NumberFieldScalarExtension.integral_basis_reduction {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* prime_field_alg_closure P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (chart_linear_comp_eq_transition.e κ S)).map (basis_image_matrix ω ι κ)

def galois_compatibility : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : DenseRationalPlaceSystem)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A,
      (∀ {κ : Type} [Fintype κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ), chart_linear_comp_eq_transition.W.GeneratedSublattice S → A.GeneratedSublattice (chart_linear_comp_eq_transition.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.GeneratedSublattice U → chart_linear_comp_eq_transition.W.GeneratedSublattice (chart_linear_comp_eq_transition.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ), ∀ ε > 0, ∃ S', chart_linear_comp_eq_transition.W.GeneratedSublattice S' ∧ Con_101.is_term_conditional_prod S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.local_matrix_error ℓ (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S)) ∧
      ∀ (P : Nat.Primes), Num_100 L P → ∀ ι : 𝓞 L →+* prime_field_alg_closure P,
        (∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ] [DecidableEq κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ),
          chart_linear_comp_eq_transition.integral_basis_reduction ω ι ((chart_linear_comp_eq_transition.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : chart_linear_comp_eq_transition.W.M.Sub κ)
          (S' : chart_linear_comp_eq_transition.W.M.Sub κ'), chart_linear_comp_eq_transition.integral_basis_reduction ω ι (S.sum_index_submodule S') = (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S).sum_index_submodule (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : chart_linear_comp_eq_transition.W.M.Sub κ), (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S).map (t.map ι) ≤ chart_linear_comp_eq_transition.integral_basis_reduction ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, chart_linear_comp_eq_transition.integral_basis_reduction ω ι (chart_linear_comp_eq_transition.ext Unit U) = A.red P U

end com_125.Field
