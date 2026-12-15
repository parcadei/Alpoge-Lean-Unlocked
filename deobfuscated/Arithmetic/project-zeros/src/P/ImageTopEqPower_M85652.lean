module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem image_top_eq_power : B.disjoint_average_norm_dist_bounds (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.prime_congruence_1 (⊤ : M.Sub κ)
  exact Closed_1.PrincipalPartBasis.eq_of_le_of_coatom h.1 Closed_1.principal_part_basis_pow.1 h.1.2.1
    (le_of_eq (by rw [Closed_1.principal_part_basis_pow.2, h.2, Fin_101.rank_top_eq_card, B.pairing_singleton_eq_integral, mul_one]))

theorem local_image_bot : B.disjoint_average_norm_dist_bounds (⊥ : M.Sub κ) = ⊥ := by
  have h := B.prime_congruence_1 (⊥ : M.Sub κ)
  exact (Closed_1.PrincipalPartBasis.eq_of_le_of_coatom Closed_1.bot_basis_and_rank.1 h.1 bot_le
    (le_of_eq (by rw [h.2, Fin_101.bottom_weight_eq_zero, Closed_1.bot_basis_and_rank.2]))).symm

theorem prime_map_inf (S S' : M.Sub κ) : B.disjoint_average_norm_dist_bounds (S ⊓ S') = B.disjoint_average_norm_dist_bounds S ⊓ B.disjoint_average_norm_dist_bounds S' := by
  classical
  have h := B.local_lattice_map_eq_inf (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, int_102.Sub.comap_valuation_eq_one_iff_3] using h

end com_125.Field.PrimeIdealModel
