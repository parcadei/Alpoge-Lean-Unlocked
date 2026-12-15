module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace com_125.Field.GradedCoefficientSystem
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem finite_rank_measure_ext {K : Type} [CommRing K] {N : Fin_101.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : Fin_101.eta_100 A = Fin_101.eta_100 C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (Fin_101.subspace_measure_strict_mono hlt).ne
  · exact heq

theorem reduction_top_1 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply finite_rank_measure_ext le_top
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, B.pairing_singleton_eq_integral, Z.diagonal_eq_one_1]

theorem reduction_bot : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply finite_rank_measure_ext bot_le
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero]

theorem bound_after_specialization (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.exi_108 (toF t)) ≤ (Z.red S).exi_108 (t.map ι) := by
  rw [← int_102.Sub.map_le_iff_le_comap_2]
  exact (Z.relation_bound_map_int_matrix t _).trans (Z.red.monotone (int_102.Sub.map_le_iff_le_comap_2.2 le_rfl))

theorem derivative_sum_reduction {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j => Z.red (U j) := by
  classical
  have hle : Z.red (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) ≤ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : prime_field_alg_closure P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : prime_field_alg_closure P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U ≤ (U j).exi_108 (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').exi_108 fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (bound_after_specialization Z e (U j))
  apply finite_rank_measure_ext hle
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, weighted_atlas_transform.rank_direct_sum_eq_sum, weighted_atlas_transform.rank_direct_sum_eq_sum]
  exact Finset.sum_congr rfl fun j _ => (Z.eventually_exists_bounded_ratio_multiplier_1 (U j)).symm

end com_125.Field.GradedCoefficientSystem
