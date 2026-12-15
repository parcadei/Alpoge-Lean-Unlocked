module
public import P.TendstoDivCardZeroIff_M54340

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

structure NormalizedPlaceMeasure (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : DenseRationalPlaceSystem) where
  M : Fin_101.{0} L
  mass : M.paired_integrals_eq_diagonal = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  rank_map_eq_card_mul : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), Fin_101.eta_100 (e κ S) = Fintype.card D * Fin_101.eta_100 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (derivation_frame_base_change b t)
  matrix_subspace_compatibility : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.exi_108 t) = (e κ' S).exi_108 (derivation_frame_base_change b t)
  map_scalar_le_2 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), UniformTestBounds b A (e κ S)
  exists_preimage_of_test_bounds : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), UniformTestBounds b A S → ∃ S', e κ S' = S

theorem NormalizedPlaceMeasure.nonempty_blowup_comparison (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : DenseRationalPlaceSystem) : Nonempty (NormalizedPlaceMeasure L b A) := by
  exact ⟨⟨ArithmeticMatrices.field_rank_measure_1 b A, ArithmeticMatrices.paired_integrals_eq_one,
    fun κ _ => ArithmeticMatrices.subspace_product_lattice_hom κ, fun _ _ => ArithmeticMatrices.injective_expand_subspace,
    fun S => ArithmeticMatrices.expanded_measure_eq_card_mul S, fun t S => ArithmeticMatrices.expand_subspace_map t S,
    fun t S => ArithmeticMatrices.expand_subspace_map_1 t S, fun S => ArithmeticMatrices.uniform_test_expand_subspace S,
    fun S h => ⟨ArithmeticMatrices.standard_test_subspace S h, ArithmeticMatrices.expand_subspace_reconstruction S h⟩⟩⟩

end com_125.Field
