module
public import P.Points_M97251
public import P.NormLeOfPowerSumBounds_M53704

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem residue_power_coeff_bound {D n : ℕ} {u : K} (hu : η.local_value_condition D u) (hn : η.residue_degree_eq_finrank_of_surjective ≤ n) :
    ∃ (z : Fin η.residue_degree_eq_finrank_of_surjective → ℂ) (a₀ : Fin η.residue_degree_eq_finrank_of_surjective), η.valued_linear_size v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.residue_degree_eq_finrank_of_surjective → ∀ M : ℝ, (∀ i, v ((η.polynomial_of_adjoin_element (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.exists_embedding_attaining_size (v := v) (B := B) u
  have hmem := hφ₀
  simp only [poi_100, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, degree_budget, h_arg_14187⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := adjoin_relation_factorization η v.embedding (transcendental_parameter j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ h_arg_14187
  have h_mem_1423 : ∀ a, φ a ∈ η.poi_100 v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 degree_budget) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact embedding_norm_le_local_size (h_mem_1423 a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.polynomial_of_adjoin_element (u ^ (j + 1))).map v.embedding).eval (prime_ideal_extension_step j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have exists_weighted_homogeneous_monic_relation : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine norm_eval_le_of_coeff_le ((natDegree_map_le).trans (hb.adjoin_polynomial_degree_le.trans exists_weighted_homogeneous_monic_relation)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem linear_size_le_degree_bound {D n : ℕ} {u : K} (hu : η.local_value_condition D u) (hn : η.residue_degree_eq_finrank_of_surjective ≤ n) {A : ℝ}
    (h : ∀ j, j < η.residue_degree_eq_finrank_of_surjective → ∀ i, v ((η.polynomial_of_adjoin_element (u ^ (j + 1))).coeff i) ≤ A) :
    η.valued_linear_size v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := residue_power_coeff_bound (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.degree_pos_of_homogeneous_zero 0)
  rw [hsup]
  refine (coordinate_norm_le_card_bound z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem valued_linear_size_le {D n : ℕ} {u : K} (hu : η.local_value_condition D u) (hn : η.residue_degree_eq_finrank_of_surjective ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.residue_degree_eq_finrank_of_surjective → ∀ i, v ((η.polynomial_of_adjoin_element (u ^ (j + 1))).coeff i) ≤ δ * η.valued_linear_size v B u ^ j) :
    η.valued_linear_size v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := residue_power_coeff_bound (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.degree_pos_of_homogeneous_zero 0).trans (by simp))
  rw [hsup]
  refine (norm_le_of_power_sum_bounds z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.residue_degree_eq_finrank_of_surjective := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end w_arith.scalar_extension_condition_1
