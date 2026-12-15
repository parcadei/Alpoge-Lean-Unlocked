module
public import P.FactorialMemPrimeOfLogNormBound_M17682
public import P.AevalMapSubring_M19582
import P.ProjectiveGeneratorsTrdegBound_M61223

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_common_number_field {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) {K : Type} [Field K] [CharP K p] [Infinite K]
    {E : Type} [Ring E] [Algebra K E] (D : ℕ) {t : Mat_100 (relation_term_degree dep) →₀ E} (ht : PeriodicSubmodule p K t)
    (h_loc_11894 : ∀ I (β : RelationTerm dep), p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (integer_weight_polynomial p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, co_mul_vec_eq_map_of_real_mul_vec, wed_100⟩ := ht.exists_periodic_model
  obtain ⟨n, M, hb, hM, com_102⟩ := PolynomialExponents.periodic_relation_of_coefficients hc ht h_loc_11894 hf hT co_mul_vec_eq_map_of_real_mul_vec wed_100
  obtain ⟨M', ν, g⟩ := hb.exists_filtered_nilpotent_system hc
  exact ⟨_, _, PolynomialExponents.filtered_nilpotent_change_bound hc hb g hM com_102⟩
end Ari_102.Pri_101.PolynomialElimination_2
