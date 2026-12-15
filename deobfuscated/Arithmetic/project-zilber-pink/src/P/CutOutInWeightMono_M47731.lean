import P.ArithmeticCompatibility_M34877
import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
namespace ArithmeticAlgebra.has_prescribed_valuation_weights_1
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation Filter
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)}

theorem eventually_height_axioms (x : complex_coordinate_condition n ℚ) : ∀ᶠ s in atTop, HeightAxioms s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem eventually_projective_point_field (D : ApproximateRootTranslations n) : ∀ᶠ s in atTop, projective_point_field_condition D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((eventually_height_axioms _).and ((T.eventually_all.2 fun x _ => eventually_height_axioms x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem eventually_standard_monomial_index (h : ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ) : ∀ᶠ s in atTop, sta_100 D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem cut_out_in_weight_mono {δ δ' : ℕ} {V} (h : CutOutInWeight_1 D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight_1 D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem finite_matrix_family_bound_1 : finite_matrix_rank_condition := fun _ em transfer_invariant_valuation_predicate lm pa mp uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible bounded_polynomial_projection S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := is_admissible_matrix.ThresholdIndexedPath.eve_100 (transfer_invariant_valuation_predicate n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := bounded_polynomial_projection n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  obtain ⟨d1, d2⟩ := mul_vec_eq_zero_of_det_ne_zero (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => cut_out_in_weight_mono ((d δ).2 Z v) le_self_add⟩
  have curve_point_vanishing_of_fiber_hypotheses : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ((eventually_ge_atTop 65536).and ((eventually_projective_point_field D).and ((eventually_standard_monomial_index gp.1).and (eventually_standard_monomial_index ar)))).exists
  exact ⟨_, reindex_sigma_of_admissible n D μ₀ h₀ Λ Γ R _ r1 r2 add_le_mul_add_div mul_pow_add_sq_le (fun x z l => curve_point_vanishing_of_fiber_hypotheses ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (curve_point_vanishing_of_fiber_hypotheses l)) _)))
    (uniform_bound_self_adjoint_integral_matrix n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 local_congruence_of_intertwining s1 s2 le_add_self le_self_add curve_point_vanishing_of_fiber_hypotheses
      (fun _ => le_add_self) d1 d2 f))⟩
end ArithmeticAlgebra.has_prescribed_valuation_weights_1
