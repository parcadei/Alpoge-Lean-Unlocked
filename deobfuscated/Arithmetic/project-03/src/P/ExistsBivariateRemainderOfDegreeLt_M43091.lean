module
public import P.AevalAevalMemDivisorSpace_M53656

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]
variable {x y : L} {G : k[X][Y]}

theorem PlaneFunctionFieldPresentation.exists_bivariate_remainder_of_degree_lt (h : PlaneFunctionFieldPresentation x y G) (hd : bivariate_total_degree_le_1 G.natDegree G)
    (hx : valuation_tuple_condition k x) {m : ℕ} {w : L} (hw : w ∈ galois_double_theta_translate ((m : ℤ) • (exists_monic_division_degree_bound k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ bivariate_total_degree_le_1 (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.finite_dimensional_of_algebraic_subextension
  have := hx.2
  have form_nonneg_of_mem := h.nat_degree_pos_of_irreducible_dvd_monic
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := mem_closure_double_theta_translate hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.exists_power_basis_bounded_generator
  have stable_subspace_of_commuting_span := h.monic_relation_over_simple_extension
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ galois_double_theta_translate (((G.natDegree : ℤ) - j) • (exists_monic_division_degree_bound k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := aeval_aeval_mem_divisor_space hx0 hy (bivariate_degree_constant (hd.coeff_degree_le_of_order j))
      rw [aevalAeval_C] at this
      convert this using 3
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact zero_mem _
  have hnm : (minpoly k⟮x⟯ y).natDegree = G.natDegree := by
    rw [← hgen, pb.natDegree_minpoly, hdim]
  have hlt : (minpolyDiv k⟮x⟯ y).natDegree < G.natDegree := by
    have := natDegree_minpolyDiv_lt (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y)
    rwa [hnm] at this
  have hc : ∀ d i, G.natDegree ≤ i + d →
      (minpolyDiv k⟮x⟯ y).coeff i ∈ galois_double_theta_translate (((G.natDegree : ℤ) - 1 - i) • (exists_monic_division_degree_bound k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, stable_subspace_of_commuting_span, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert mul_mem_divisor_space_add (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      galois_double_theta_translate (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (exists_monic_division_degree_bound k x)⁻) := by
    intro i
    convert mul_mem_divisor_space_add hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ h_loc_22787 using fun i => trace_eq_aeval_generator hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine bivariate_total_degree_le_1.pol_100 _ fun i _ => ((bivariate_degree_constant (hQ i)).mul (bivariate_degree_y.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.derivative_ne_zero_iff.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [stable_subspace_of_commuting_span, derivative_map, aeval_adjoin_generator]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, h_loc_22787,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end w_arith.scalar_extension_condition_1
