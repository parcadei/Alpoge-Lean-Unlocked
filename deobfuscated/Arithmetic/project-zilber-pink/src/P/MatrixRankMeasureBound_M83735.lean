module

public import P.BasePreservingActionOnLattice_M88240
public import P.MapBlockDiagonalProduct_M17221
public import P.DenseRationalPlaceSystem_M32461

@[expose] public section

noncomputable section
namespace Ari_102
open ProjectiveMatrix

universe u

theorem Fin_101.BaseChange.matrix_rank_measure_bound (P : Nat.Primes) [Fact P.1.Prime] {M : Fin_101.{u} (ZMod P.1)} {N : Fin_101.{u} (prime_field_alg_closure P)}
    (B : Fin_101.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (prime_field_alg_closure P)) (A : M.Sub ι) :
    Fin_101.eta_100 (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = Fin_101.eta_100 (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (prime_field_alg_closure P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (prime_field_alg_closure P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let transform_complex_function : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (prime_field_alg_closure P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (prime_field_alg_closure P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : transform_complex_function.map F.val = t := by ext k i; rfl
  have h2 : (transform_complex_function.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (transform_complex_function k i) : F) : prime_field_alg_closure P) = t k i ^ P.1
    change (((transform_complex_function k i) ^ P.1 : F) : prime_field_alg_closure P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b transform_complex_function A
  have r2 := B.reg F b (transform_complex_function.map σ) A
  have exists_ring_maps_with_nilpotent_images := rank_restrict_scalars_bound (M := M) σ b b transform_complex_function A
  rw [h1] at r1
  rw [h2] at r2
  change _ = Fin_101.eta_100 (M := M) ((int_102.Sub.wei_100 fun _ => A).map (restrict_scalars_matrix_1 b transform_complex_function)) at r1
  change _ = Fin_101.eta_100 (M := M) ((int_102.Sub.wei_100 fun _ => A).map (restrict_scalars_matrix_1 b (transform_complex_function.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' exists_ring_maps_with_nilpotent_images

end Ari_102
