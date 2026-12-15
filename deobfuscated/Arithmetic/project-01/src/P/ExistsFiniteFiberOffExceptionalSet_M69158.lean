import P.ExplicitBounds_M91209
import P.FilteredPieceLeHomogeneousImage_M58420

open MvPolynomial w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace SmoothHypersurfaces_1

theorem sum_finite_place_le_height.exi_113 (weierstrass_invariants_and_torsion_mem : EquivariantDomainMap) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : ProjectiveImageCriterion ℚ K} {Δ : dyadic_derivation_condition.GradedEquationFamily Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (wei_121 : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.IntegralMonicRelation O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (pair_eq_code_of_equality : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * tendsto_of_flat_valuation_transfer τ i * ρ ^ m ∈ O) :
    Δ.projective_tuple_condition_1 m τ fun i => f * tendsto_of_flat_valuation_transfer τ i := by
  refine ⟨p0, (weierstrass_invariants_and_torsion_mem ℚ K p m τ f).1 ind pair_eq_code_of_equality, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, map_zeta_ratio_inv_action, e⟩ := (weierstrass_invariants_and_torsion_mem ℚ K p m τ (f * tendsto_of_flat_valuation_transfer τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (map_zeta_ratio_inv_action a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨wei_121, g⟩, fun a => (l a).trans_eq (by simp [wei_121]), e⟩

theorem number_field_valuation_of_domain_map : dyadic_derivation_condition.bombieri_lang_condition_3 → EquivariantDomainMap → projective_height_bound_of_valuation_tests → log_height_ratio_bound_by_discriminant := by
  intro exists_support_pairing weierstrass_invariants_and_torsion_mem permuted_coordinate_valuation_gap K ι _ _ _ s p m x ψ τ f adjoin_image_eq_top_of_base_change psi_cast_add ind pair_eq_code_of_equality fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, h_loc_21154, hπ, wei_121, alt, -, reduction_of_canonical_height_hypotheses⟩ := permuted_coordinate_valuation_gap K ι s x ψ adjoin_image_eq_top_of_base_change psi_cast_add
  obtain ⟨e, q, c, c0, hq⟩ := sum_finite_place_le_height.filtered_piece_le_homogeneous_image Y.x_zero Y.integral_comparison_eq fun i => f * tendsto_of_flat_valuation_transfer τ i
  obtain ⟨G, g, -, symmetric_shear_conjugation, h⟩ := exists_support_pairing ℚ K Y Δ p m e τ _ q c (sum_finite_place_le_height.exi_113 weierstrass_invariants_and_torsion_mem wei_121 alt p0 ind pair_eq_code_of_equality fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := sum_finite_place_le_height.pull h_loc_21154 hπ c0 pair_eq_code_of_equality (fun i => (hq i).2) symmetric_shear_conjugation
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr is_compatible_lie_extension on n good a => ?_⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined, -, valuation_of_lie_reduction_1⟩ := t F y _ rfl on n
  have b := reduction_of_canonical_height_hypotheses F y N is_compatible_lie_extension on good
  rw [hr] at b
  rw [valuation_of_lie_reduction_1]
  exact sum_finite_place_le_height.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ matrix_submodule_bound_combined) b a

end SmoothHypersurfaces_1
