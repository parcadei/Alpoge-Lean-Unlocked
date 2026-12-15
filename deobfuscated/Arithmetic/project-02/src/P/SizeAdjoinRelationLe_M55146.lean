module
public import P.ValuationLeIffInvMulMemComap_M19231
public import P.LeJumpOfLeIterate_M54223
public import P.AlgebraicRootBasisBound_M82448

@[expose] public section

noncomputable section

open NumberField Polynomial
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G)
  {b : ℕ}
include hG

omit hG in
private theorem residue_polynomial_power_identity {η : Frame F K} {u : K} (hu : η.plane_parametrization_condition u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.residue_degree_eq_finrank_of_surjective) :
    (η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - k) * η.polynomial_of_adjoin_element (u ^ (r - k)) := by
  rw [hu.adjoin_relation_coeff_identity hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.plane_parametrization_condition.size_adjoin_relation_le {η : Frame F K} {u : K} (hu : η.plane_parametrization_condition u) (hη : η.residue_degree_eq_finrank_of_surjective ≤ b)
    (h : ∀ j < η.residue_degree_eq_finrank_of_surjective, (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (η.polynomial_of_adjoin_element (u ^ (j + 1))) ≤ b) :
    (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (η.adjoin_relation_polynomial u) ≤ jump_1 G b := by
  set ν := field_weight_filtration F J
  set n := η.residue_degree_eq_finrank_of_surjective
  have key : ∀ r, r ≤ n → ν.map_pow_and_aeval_of_map_mul_right.size ((η.adjoin_relation_polynomial u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.adjoin_relation_polynomial u).coeff (n - 0) = 1 := by
        have hm := (η.adjoin_relation_monic u).leadingCoeff
        rw [leadingCoeff, η.adjoin_relation_nat_degree] at hm
        exact hm
      rw [h1]
      exact ν.map_pow_and_aeval_of_map_mul_right.one_le_log_norm_discr_sum hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.map_pow_and_aeval_of_map_mul_right.size ((η.adjoin_relation_polynomial u).coeff (n - k) * η.polynomial_of_adjoin_element (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.map_pow_and_aeval_of_map_mul_right.size ((η.adjoin_relation_polynomial u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.map_pow_and_aeval_of_map_mul_right.size (η.polynomial_of_adjoin_element (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.hei_100 i this
      exact ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG h₁ h₂
    have hs := ν.map_pow_and_aeval_of_map_mul_right.bound_of_disjoint_prime_supports hG (hG.hei_100 (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.map_pow_and_aeval_of_map_mul_right.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.polynomial_size_constant_le _).trans ?_
      rw [ν.alg_of_size_neg]
      show (field_weight_filtration F J).size ((r : F))⁻¹ ≤ _
      rw [filtration_size_inv]
      exact hG.hei_100 _ (((field_weight_filtration F J).size_nat_cast_le r).trans (hrn.trans hη))
    rw [residue_polynomial_power_identity hu hr0 hrn, hi]
    exact ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG hc hs
  have hcoeff : ∀ j, ν.map_pow_and_aeval_of_map_mul_right.size ((η.adjoin_relation_polynomial u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.adjoin_relation_nat_degree]; omega)]
      exact ν.map_pow_and_aeval_of_map_mul_right.nonneg_of_filtration_level hG
  have exists_weighted_homogeneous_monic_relation : (η.adjoin_relation_polynomial u).natDegree ≤ G^[3 * b] b := by
    rw [η.adjoin_relation_nat_degree]
    exact hG.hei_100 _ hη
  have hP : ν.energy_gap_le_perturbed_norm_sq.size (η.adjoin_relation_polynomial u) ≤ G^[3 * b + 1] b := ν.map_pow_and_aeval_of_map_mul_right.size_le_of_degree_coeff_le hG exists_weighted_homogeneous_monic_relation hcoeff
  refine hP.trans (hG.iterate_le_jump_2 ?_)
  have h3 : 3 ≤ G^[2] b := hG.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.hei_100 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.step_succ_le_step (hG.mat_101 h3 hb)
  exact hG.up h4 (by norm_num)

end w_arith.scalar_extension_condition_1
