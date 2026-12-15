import P.EventuallyEqChartTransition_M32855

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField finite_scale_index.H.ValuedFieldIntegration Classical

theorem exists_limit_polynomial_system (mono : finite_enlargement_for_weighted_tuples) {κ : Type} [Fintype κ] (G : ConvexEquivariantParametrization κ) : ∃ (Ψ : Finset G.K) (N e : ℕ) (h : MvPolynomial κ ℤ), 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ insert 0 Ψ, ψ ∈ mem_valuation_subring_of_over G.x) ∧ (∀ o, G.M * G.ξ o ∈ insert 0 Ψ) ∧ (∀ a, ∃ t : Fin G.n → G.K, weighted_tuple_condition Ψ N e a t) ∧ aeval G.ξ h ≠ 0 ∧
    ∀ pt : divisor_section_space_1 G.x →+* ℂ, aeval (fun o => val pt (G.ξ o)) h ≠ 0 → ∀ ψ ∈ Ψ, val pt ψ ≠ 0 := by
  obtain ⟨Ψ, N, e, sub, is_compatible_lie_extension, e0, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) G.bas.1 fun φ h => by
    obtain ⟨a, h⟩ := Finset.mem_erase.1 h
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨a, G.int o⟩
  obtain ⟨F, fixed_subfield, hF⟩ := polynomial_ideal_degree_condition.eval_div_mem_valuation_subring Ψ fun ψ h => (hΨ ψ h).2
  obtain ⟨h, common_divisor_coordinates⟩ := pow_mul_aeval_mem (eval_int_mv_polynomial G.ξ).range G.cont_diff_and_polynomial_of_linear_generators (f := F) le_rfl
  replace common_divisor_coordinates : aeval G.ξ h = G.M ^ F.totalDegree * eval_int_mv_polynomial G.x F := common_divisor_coordinates
  refine ⟨Ψ, N, e, h, is_compatible_lie_extension, e0, Finset.forall_mem_insert _ _ _ |>.2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2⟩, fun o => Finset.mem_insert.2
    (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2 ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩)), tow,
    common_divisor_coordinates ▸ mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')) ((map_ne_zero_iff _ (eval_int_mv_polynomial_injective G.bas.1)).2 fixed_subfield), fun pt a ψ b c => a ?_⟩
  rw [← place_aeval pt G.matrix_relation_of_mem, common_divisor_coordinates, ← div_mul_cancel₀ (eval_int_mv_polynomial G.x F) (hΨ ψ b).1, ← mul_assoc,
    residue_congr_mul pt (mul_mem (pow_mem (natCast_mem _ _) _) (mem_field_of_mem_valuation_set (hF ψ b))) (mem_field_of_mem_valuation_set (hΨ ψ b).2), c, mul_zero]

theorem span_mul_mono : analytic_system_condition := by
  intro exists_injective_aeval_in_adjoin eqn mono loc hB hH D C ζ z m₀ operator_relations_of_anticommutation
  choose Ψ N e h is_compatible_lie_extension e0 hΨ exists_subst_hom_preserving_constant tow h0 nz using exists_limit_polynomial_system mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen local_orbit_comparison using fun c₀ => smooth_exterior_expression exists_injective_aeval_in_adjoin z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → uniform_polynomial_criterion C (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × ConvexEquivariantParametrization (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ uniform_polynomial_criterion C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun projection_eq_of_bracket_eq_zero c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (ExtendedLieSubalgebraData (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => two_le_parameter (m := m) (m₀ := m₀) loc hB hH z operator_relations_of_anticommutation i.1.2 (is_compatible_lie_extension _) (e0 _) (hΨ _) (exists_subst_hom_preserving_constant _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3 + 1)).mul (((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const (C.r 3 + 1)).mul .analytic_at_matrix_of).pow c)
  refine ⟨m, d + c, fun y k η U N₀ P v 𝒬 combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (LatticeSpanningWitness.lattice_spanning_card_mul (W := SubspaceDivisorData C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, reduction_of_canonical_height_hypotheses, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := reduction_of_canonical_height_hypotheses.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, a1, a2, pt, a3⟩ := local_orbit_comparison c₀ _ ⟨y, combine_arithmetic_bounds.1, (g p b).1, rfl⟩
    have o : uniform_polynomial_criterion C fun c => G.j (G.ξ (some c)) := (off c₀ y combine_arithmetic_bounds.1 (g p b).1).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, place_val_zero]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η U N₀ v _ s pt combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr (BinaryPolynomial_1.trans PP) (hk.trans PP) (g p b).1 a3
      (nz G pt (by rwa [funext a3])) fun p b => (g p b).2).mono (fun _ h => h.mono eta_pos (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg eta_pos P0.le]

end finite_scale_index.H.U
