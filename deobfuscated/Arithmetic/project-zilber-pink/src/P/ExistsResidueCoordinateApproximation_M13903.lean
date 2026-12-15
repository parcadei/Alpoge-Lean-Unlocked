module
public import P.UniformBasisCoordinates_M00621
public import P.MaxEntryValuationLtInverseBound_M15793

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace IntegralBasisPrimeParameters
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem exists_residue_coordinate_approximation {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : characteristic_locus → (Fin (G.n + 1) → mem_of_coordinate_extension D m), siegel_uniformization_1 E ∧
      thi_100 (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ basis_coordinates_mod b m (G.integral_coordinate_family k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.base_bound_pos
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (Fin (G.n + 1) → mem_of_coordinate_extension D m) (ResidueSums.loc_const ())
    refine ⟨E, hE, ?_⟩
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 fun ω ⟨j, _, eva_108⟩ => eva_108 (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases h_le_1496 : m ≤ G.B₀
  · obtain ⟨F, hF, h_monic_44⟩ := FiniteFieldFamilies.exists_bounded_orbit_family_1 G G.Z (FiniteFieldFamilies.uniform_coordinates_pair_z G) m h_le_1496 h_le_1496
    have hei_109 : ∀ j < k, G.integral_coordinate_family k j = FiniteFieldFamilies.thr_101 G G.Z j := fun j hj => by
      unfold integral_coordinate_family FiniteFieldFamilies.thr_101
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.integral_coordinate_family k G.n = FiniteFieldFamilies.thr_101 G G.Z G.n := fun analytic_bound_of_normalizer_reduction => by
      unfold integral_coordinate_family FiniteFieldFamilies.thr_101
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [exi_138, recursive_residue_lift_1]
    have hchain : ∀ j, k < j → j < G.n →
        thi_100 (fun ω => G.integral_coordinate_family k j ω ≠ FiniteFieldFamilies.thr_101 G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.integral_coordinate_family k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.integral_coordinate_family k j = G.exi_138 j := by unfold integral_coordinate_family; rw [ite_eq_right (by omega)]
      have e2 : G.integral_coordinate_family k (j + 1) = G.exi_138 (j + 1) := by unfold integral_coordinate_family; rw [ite_eq_right (by omega)]
      have spe_100 : FiniteFieldFamilies.thr_101 G G.Z j = fun ω => exists_uniform_adjoint_residual_bound b (G.X j ω) := by
        unfold FiniteFieldFamilies.thr_101; rw [ite_eq_left hjn]
      rw [e1, e2, spe_100]
      exact G.minor_average_bound hjn
    obtain ⟨E, hE, h_loc_18923⟩ := BasisCoordinates.basis_coordinate_error_estimate b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (FiniteFieldFamilies.thr_101 G G.Z) (G.integral_coordinate_family k) hF _ h_monic_44 (by positivity) hei_109 htop hchain
    refine ⟨E, hE, le_trans h_loc_18923 ?_⟩
    rw [FiniteFieldFamilies.sum_fin_eq_mul_add_last]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (Fin (G.n + 1) → mem_of_coordinate_extension D m) (ResidueSums.loc_const ())
    refine ⟨E, hE, le_trans (ResidueSums.event_weight_le_one _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp h_le_1496).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem exists_distinct_coordinate_mismatch {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : characteristic_locus → (Fin (G.n + 1) → mem_of_coordinate_extension D m), siegel_uniformization_1 E ∧
      thi_100 (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ basis_coordinates_mod b m (G.integral_prime_coordinate c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.is_conjugate_at_level + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.base_bound_pos
  have hQ : (0 : ℝ) < G.is_conjugate_at_level := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.is_conjugate_at_level)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (Fin (G.n + 1) → mem_of_coordinate_extension D m) (ResidueSums.loc_const ())
    refine ⟨E, hE, ?_⟩
    rw [ResidueSums.measure_eq_zero_of_forall_not_1 fun ω ⟨j, _, eva_108⟩ => eva_108 (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.is_conjugate_at_level
  · obtain ⟨F, hF, h_monic_44⟩ :=
      FiniteFieldFamilies.exists_bounded_orbit_family_1 G G.R (FiniteFieldFamilies.uniform_coordinates_pair_r G) m hm.1 hm.2
    have hei_109 : ∀ j < k, G.integral_prime_coordinate c₀ k j = FiniteFieldFamilies.thr_101 G G.R j := fun j hj => by
      unfold integral_prime_coordinate FiniteFieldFamilies.thr_101
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.integral_prime_coordinate c₀ k G.n = FiniteFieldFamilies.thr_101 G G.R G.n := fun analytic_bound_of_normalizer_reduction => by
      unfold integral_prime_coordinate FiniteFieldFamilies.thr_101
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        thi_100 (fun ω => G.integral_prime_coordinate c₀ k j ω ≠ FiniteFieldFamilies.thr_101 G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.integral_prime_coordinate c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.integral_prime_coordinate c₀ k j = G.small (G.witt_root_polynomial_bounds c₀) j := by
        unfold integral_prime_coordinate; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have spe_100 : ∀ ω, FiniteFieldFamilies.thr_101 G G.R j ω = exists_uniform_adjoint_residual_bound b (G.X j ω) := fun ω => by
        unfold FiniteFieldFamilies.thr_101; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.integral_prime_coordinate c₀ k (j + 1) ω =
          G.π j * G.small (G.witt_root_polynomial_bounds c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.witt_root_polynomial_bounds c₀) (j + 1) = G.witt_root_polynomial_bounds c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.integral_prime_coordinate c₀ k (j + 1) = fun ω => exists_uniform_adjoint_residual_bound b (G.R ω) := by
            unfold integral_prime_coordinate; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, witt_root_polynomial_bounds, mul_assoc]
        · have hh : G.integral_prime_coordinate c₀ k (j + 1) = G.small (G.witt_root_polynomial_bounds c₀) (j + 1) := by
            unfold integral_prime_coordinate; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (ResidueSums.frame_matrix_congr fun ω => ?_)) (G.adjoint_residual_sum_le_inv hc hjn)
      rw [e1, spe_100 ω, e2 ω]
    obtain ⟨E, hE, h_loc_18923⟩ := BasisCoordinates.basis_coordinate_error_estimate b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (FiniteFieldFamilies.thr_101 G G.R) (G.integral_prime_coordinate c₀ k) hF _ h_monic_44 (by positivity) hei_109 htop hchain
    refine ⟨E, hE, le_trans h_loc_18923 ?_⟩
    rw [FiniteFieldFamilies.sum_fin_eq_mul_add_last]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.is_conjugate_at_level := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.is_conjugate_at_level + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.is_conjugate_at_level) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (Fin (G.n + 1) → mem_of_coordinate_extension D m) (ResidueSums.loc_const ())
    refine ⟨E, hE, le_trans (ResidueSums.event_weight_le_one _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have h_loc_23187 : (0 : ℝ) ≤ 2 * m / G.is_conjugate_at_level := by positivity
    have h_loc_18645 : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.is_conjugate_at_level + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.is_conjugate_at_level := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.is_conjugate_at_level := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end IntegralBasisPrimeParameters
end com_125.Field
