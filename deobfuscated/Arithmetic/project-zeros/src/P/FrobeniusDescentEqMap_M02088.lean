module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem frobenius_descent_eq_map (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.frobenius_descent_of_stable (toPol_101 t) S = S.map t := by
  rw [frobenius_descent_of_stable, B.iso_map, OrderIso.apply_symm_apply]

theorem relative_join_transport (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.frobenius_descent_of_stable t A ⊔ C) C = B.T.rel A (B.eventually_distance_bound_of_rationality t C) := by
  have h1 : B.frobenius_descent_of_stable t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.frobenius_descent_of_stable t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.relative_submodule_measure_3.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.rel_iso _ _
    _ = B.relative_submodule_measure_3.rel ((B.iso ι).symm A) (((B.iso κ).symm C).exi_108 t) := B.relative_submodule_measure_3.rel_map _ _ _
    _ = B.T.rel A (B.eventually_distance_bound_of_rationality t C) := by
        rw [← B.rel_iso, OrderIso.apply_symm_apply]; rfl

end com_125.Field.PrimeIdealModel
