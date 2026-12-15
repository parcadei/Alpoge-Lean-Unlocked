module
public import P.MemFinitePlaceSubringIff_M81500

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem mem_finite_place_subring_of_relation {u : K} (hu : η.plane_parametrization_condition u) {n : ℕ} (hn : η.residue_degree_eq_finrank_of_surjective ≤ n)
    (h : ∀ j, j < η.residue_degree_eq_finrank_of_surjective → integral_at_prime l (((n.factorial : F)⁻¹) • η.polynomial_of_adjoin_element (u ^ (j + 1)))) :
    u ∈ η.finite_place_subring l := by
  have hP := adjoin_relation_monic (η := η) u
  have exists_weighted_homogeneous_monic_relation := adjoin_relation_nat_degree (η := η) u
  have key : ∀ j, j ≤ η.residue_degree_eq_finrank_of_surjective → aeval η.T ((η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - j)) ∈ η.finite_place_subring l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← exists_weighted_homogeneous_monic_relation, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have h_loc_21538 : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - i) * ((n.factorial : F)⁻¹ • η.polynomial_of_adjoin_element (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.adjoin_relation_coeff_identity hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (aeval_mem_finite_place_subring ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine mem_finite_place_iff_monic_relation.2 ⟨η.adjoin_relation_polynomial u, hP, fun k => ?_, hu.aeval_adjoin_relation_eq_zero⟩
  rcases le_or_gt k η.residue_degree_eq_finrank_of_surjective with hk | hk
  · have := key (η.residue_degree_eq_finrank_of_surjective - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact coeff_condition_of_mem_finite_place this
  · rw [coeff_eq_zero_of_natDegree_lt (exists_weighted_homogeneous_monic_relation ▸ hk)]
    intro i
    simp

theorem scaled_element_mem_of_power_membership {u : K} (hu : u ∈ η.finite_place_subring l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.residue_degree_eq_finrank_of_surjective ≤ n)
    (h : ∀ j, j < η.residue_degree_eq_finrank_of_surjective → integral_at_prime l (((n.factorial : F) * c ^ n)⁻¹ • η.polynomial_of_adjoin_element (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.finite_place_subring l := by
  have hu' := plane_parametrization_of_mem_place_subring hu
  refine mem_finite_place_subring_of_relation (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, polynomial_of_adjoin_smul (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.polynomial_of_adjoin_element (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.polynomial_of_adjoin_element (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine coeff_condition_of_mem_finite_place (η := η) ?_
  rw [map_smul]
  exact smul_mem_finite_place_subring (by rw [map_pow]; exact pow_le_one' hc _) (aeval_mem_finite_place_subring (h j hj))

end Frame

end w_arith.scalar_extension_condition_1
