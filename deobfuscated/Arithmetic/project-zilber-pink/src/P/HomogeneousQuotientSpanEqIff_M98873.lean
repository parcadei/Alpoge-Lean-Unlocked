import P.IntegralBaseOfPositiveLevel_M95768

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)

variable {D : IsHypersurfacePresentation}

theorem lie_congruences_symm {u u' : ℕ → transform_compatible D.n ℤ} (h : CompatibleLieCongruences D u u') : CompatibleLieCongruences D u' u :=
  ⟨fun N N' a b => (h.cyclotomic_exponents_compatible N N' a b).symm, fun N a x => (h.exists_integral_commutator_expansion N a x).symm, fun N a => (h.inv N a).symm⟩

theorem mem_line_stabilizer_iff_adjoint_zero {t z : complex_coordinate_condition D.n ℚ} : z ∈ D.exists_common_valuation_denominator (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [mem_matrix_centralizer_iff, ad_mul_vec_eq_neg_swap, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [ad_smul_of_comm_ring, smul_mulVec, h, smul_zero]

theorem killing_pairing_int_cast (a b : complex_coordinate_condition D.n ℤ) : killing_pairing_ne_zero D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = (killing_pairing_ne_zero D a b : ℤ) := by
  simp [killing_pairing_ne_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration, mulVec, dotProduct]

theorem homogeneous_quotient_span_eq_iff (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (k : K) (transcendence_basis_specialization_step : multivariate_polynomial_analytic_hypothesis) (c1 : exists_dvd_of_box_dimension) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (pc : joint_weight_filtration) (finite_criterion_of_specialization : adjoint_span_continuity_condition) (cartan_sum_bracket_generators : polynomial_analyticity_condition_1) : adjoint_translation_formula := by
  intro D C σ y u U t y₁ m inu_100 hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := matrix_reduction_of_auxiliary_bounds D (graded_matrix_ring C) σ y y u U (c1 D C) m inu_100
  obtain ⟨u', mem_weight_of_fixed_of_mem_weight, -⟩ := (m0 D (graded_matrix_ring C) σ y y u m).1
  have eventually_one_le_weighted_norm_sq := cartan_sum_bracket_generators D C σ y u U m inu_100
  obtain rfl : U = U' := by
    have b := (k D u u' mem_weight_of_fixed_of_mem_weight _ _ ((k D u u' mem_weight_of_fixed_of_mem_weight U U' a1).2.1 U U eventually_one_le_weighted_norm_sq).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, le_one_sub_inv_mul⟩ := a3 y₁ hw
  have commuting_span_involution_bound : FinitePrefixPermutation v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := le_one_sub_inv_mul N hN
    obtain ⟨b, hb, spe_100⟩ := eventually_one_le_weighted_norm_sq N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ inu_100 e1).1.le ⟨_, hb, (local_approximation_bound.int_mul_vec_cast_rat _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (spe_100 j).mul_left _
  obtain ⟨v', stable_under_fiber_extension, -⟩ := (m0 D (graded_matrix_ring C) σ y₁ x v mv).1
  obtain ⟨l1, exists_square_decomposition_of_quartic, -⟩ := transcendence_basis_specialization_step D v v' stable_under_fiber_extension
  have hd := fun a h => finite_criterion_of_specialization D (graded_matrix_ring C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (ad_mul_vec_self_1 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U commuting_span_involution_bound p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : FinitePrefixPermutation v (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'}) := exists_square_decomposition_of_quartic _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (lie_congruences_symm stable_under_fiber_extension) _ _ ((k D v' v (lie_congruences_symm stable_under_fiber_extension) U U ((k D v v' stable_under_fiber_extension U U commuting_span_involution_bound).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' stable_under_fiber_extension _ _ d1).2.2.2.1).1).1
    have d3 : FinitePrefixPermutation v (U ⊓ D.exists_common_valuation_denominator (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t})) (U ⊓ D.exists_common_valuation_denominator (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'}) ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule x)) :=
      exists_square_decomposition_of_quartic _ _ fun b hb => by
        have e := mem_line_stabilizer_iff_adjoint_zero.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U commuting_span_involution_bound hb.1, mem_line_stabilizer_iff_adjoint_zero.2 ?_⟩, (mem_iff_centralizes hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have analytic_complexity_bound := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' stable_under_fiber_extension _ _ d3).1)
    exact (mem_iff_centralizes hx.1).1 (analytic_complexity_bound.ge ⟨ha, mem_line_stabilizer_iff_adjoint_zero.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [killing_pairing_int_cast, killing_pairing_int_cast] at this
    exact_mod_cast this.symm

end finite_scale_index.fib_100.descends_to_subfield
