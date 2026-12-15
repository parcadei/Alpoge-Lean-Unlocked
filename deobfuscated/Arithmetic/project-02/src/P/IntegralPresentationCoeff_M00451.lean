module
public import P.IntegralValuationPresentation_M84034
import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem IntegralValuationPresentation.aeval_mem_of_integral_coeffs (h : η.IntegralValuationPresentation l W y G) {Q : F[X]} (hQ : integral_at_prime l Q) :
    aeval η.T Q ∈ W :=
  h.finite_place_subring_subset_valuation (aeval_mem_finite_place_subring hQ)

private theorem IntegralValuationPresentation.integral_presentation_coeff (h : η.IntegralValuationPresentation l W y G) (j : ℕ) : integral_at_prime l (G.coeff j) := by
  have hP := h.energy_gap_le_perturbed_norm_sq
  have hlt : (G - X ^ G.natDegree).natDegree < η.residue_degree_eq_finrank_of_surjective := by
    rw [Frame.residue_degree_eq_finrank_of_surjective, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.nat_degree_pos_of_irreducible_dvd_monic
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.snd_mem_ring _)
  have hc := h.low_degree_eval_condition _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem IntegralValuationPresentation.mem_finite_place_subring_of_integral (h : η.IntegralValuationPresentation l W y G) {u : K} (hu : η.plane_parametrization_condition u)
    (ht : ∀ j, j < η.residue_degree_eq_finrank_of_surjective → integral_at_prime l (η.polynomial_of_adjoin_element (u * y ^ j))) : u ∈ η.finite_place_subring l := by
  have hP := h.energy_gap_le_perturbed_norm_sq
  have hy : η.plane_parametrization_condition y := plane_parametrization_of_mem_place_subring h.mem_finite_place_subring
  refine h.mem_finite_place_subring_iff hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.exists_power_basis_bounded_generator
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have height_ratio_le : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
    set N := (minpolyDiv F⟮η.T⟯ y).natDegree + 1
    suffices ∀ k i, N ≤ i + k → (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W from fun i => this N i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv, hP.monic_relation_over_simple_extension, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.snd_mem_ring)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.aeval_mem_of_integral_coeffs (h.integral_presentation_coeff _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.monic_relation_over_simple_extension, derivative_map, aeval_adjoin_generator,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (height_ratio_le _) h.inv_aeval_derivative_mem)
  have hi : (i : ℕ) < η.residue_degree_eq_finrank_of_surjective := by
    have h2 := i.2
    rw [Frame.residue_degree_eq_finrank_of_surjective, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [plane_parametrization_condition.trace_power_specialization (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.aeval_mem_of_integral_coeffs (ht _ hi)

omit [NumberField F] in
theorem local_value_of_plane_presentation (h : PlaneFunctionFieldPresentation η.T y G) (hG : bivariate_total_degree_le_1 G.natDegree G) : η.local_value_condition 1 y := by
  refine local_bound_of_coeff_degree h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end w_arith.scalar_extension_condition_1
