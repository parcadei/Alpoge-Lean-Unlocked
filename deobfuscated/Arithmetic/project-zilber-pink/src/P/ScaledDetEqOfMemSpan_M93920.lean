import P.FiniteRelationWitnesses_M03304
import P.ExistsSimultaneousValuationWitness_M65830
import P.ExistsFractionOfAdjoinEq_M67010
import P.ExistsGeometricBoundOfGenerators_M57893
import P.IntegralLieMatrixRealization_M70006

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.root_pairing_trichotomy_2
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.H.PolynomialSubfields finite_scale_index.H.PolynomialValuations finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P
open SiegelGeometry.scalar_extension_condition_1 (eval_int_mv_polynomial)
open SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 (Int_100)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : transform_compatible n ℂ} {D : IsHypersurfacePresentation}

theorem eval_weighted_scaling {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : coefficient_condition_2 j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (eval_int_mv_polynomial t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (eval_int_mv_polynomial t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, eval_int_mv_polynomial t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, SiegelGeometry.CompatibleRealComplexCoordinates.eval_smul_of_homogeneous ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem scaled_det_eq_of_mem_span (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (finite_scale_index.N.mul_lt_one_of_le_of_lt_3 ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem norm_lt_one_iff_mem_of_fraction (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_nat_cast_eq_one_of_not_dvd O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact finite_scale_index.N.mul_lt_one_of_le_of_lt_3 ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem local_operator_conjugation (cn : smooth_continuity_condition_2) {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) (y : complex_coordinate_condition D.n ℝ) : D.exi_101 (arithmeticAction_1 γ y) = local_parameter D γ * D.exi_101 y * local_parameter D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = local_parameter D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : local_parameter D γ * D.complex_structure_intertwine y = D.complex_structure_intertwine (arithmeticAction_1 γ y) * local_parameter D γ := by
    have := (fib_100.Ab.product_automorphism_of_real ((cn D).2.2.1 γ h).1).2 (block_mem_lie_algebra_iff y)
    rw [← e, IsHypersurfacePresentation.complex_structure_intertwine, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : local_parameter D γ * D.exi_101 y = D.exi_101 (arithmeticAction_1 γ y) * local_parameter D γ := by
    simp only [IsHypersurfacePresentation.exi_101, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (local_parameter D γ), a, mul_assoc]
  rw [b, mul_assoc, show local_parameter D γ * local_parameter D γ⁻¹ = 1 from (L.lift_mul_inv_and_inv_mul γ).1, mul_one]
theorem exists_unimodular_of_eval_independent {γ : matrix_transformation_group D.n} {g : transform_compatible D.n ℚ} {w s : transform_compatible D.n ℤ} {P : transform_compatible D.n ℂ} (u : IsUnit g.det) (e : g * inv_height_bound_iff_mul_mem γ⁻¹ * differential_coefficient_eval w = differential_coefficient_eval s * (g * inv_height_bound_iff_mul_mem γ⁻¹))
    (h : ∀ i j, O.valuation ((intermediate_field_of_polynomial_hypotheses g * P : transform_compatible D.n ℂ) i j) < 1 ∧ ((1 - P) * intermediate_field_of_polynomial_hypotheses g⁻¹ : transform_compatible D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - local_parameter D γ * P * local_parameter D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (local_parameter D γ * P * local_parameter D γ⁻¹) : transform_compatible D.n ℂ) i j) < 1 := by
  have z : ∀ a : transform_compatible D.n ℤ, (Rat.castHom ℂ).mapMatrix (differential_coefficient_eval a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : intermediate_field_of_polynomial_hypotheses g * local_parameter D γ⁻¹ * w.map Int.cast = s.map Int.cast * (intermediate_field_of_polynomial_hypotheses g * local_parameter D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show inv_height_bound_iff_mul_mem γ⁻¹ = differential_coefficient_eval (γ⁻¹).1 from rfl, z] at this
  have g1 : intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : local_parameter D γ * local_parameter D γ⁻¹ = 1 := (L.lift_mul_inv_and_inv_mul γ).1
  have lift_compatibility_of_intertwining : local_parameter D γ⁻¹ * local_parameter D γ = 1 := (L.lift_mul_inv_and_inv_mul γ).2
  have : (1 - local_parameter D γ * P * local_parameter D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (local_parameter D γ * P * local_parameter D γ⁻¹) =
      local_parameter D γ * ((1 - P) * intermediate_field_of_polynomial_hypotheses g⁻¹ * (s.map Int.cast * (intermediate_field_of_polynomial_hypotheses g * P * local_parameter D γ⁻¹))) := by
    have k : local_parameter D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * local_parameter D γ = intermediate_field_of_polynomial_hypotheses g⁻¹ * s.map Int.cast * intermediate_field_of_polynomial_hypotheses g := by
      rw [← one_mul (local_parameter D γ⁻¹), ← g1, mul_assoc (intermediate_field_of_polynomial_hypotheses g⁻¹), mul_assoc (intermediate_field_of_polynomial_hypotheses g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, lift_compatibility_of_intertwining, mul_one, mul_assoc]
    calc _ = local_parameter D γ * (1 - P) * (local_parameter D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * local_parameter D γ) * (P * local_parameter D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (scaled_det_eq_of_mem_span (fun _ _ => intCast_mem O _) (scaled_det_eq_of_mem_span (fun i j => (h i j).2) (scaled_det_eq_of_mem_span (fun _ _ => intCast_mem O _)
    (scaled_det_eq_of_mem_span (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem analytic_bound_of_valuation_estimates : stabilizer_lift_compatibility_of_local_data := by
  intro lv polynomial_continuity_condition_holds_1 analytic_condition_of_graded_generators cn m0 pc hk core scale_dominates_trace_sum_mul cos level_correspondence_compatibility_1 scaled_pair_sum exists_simultaneous_valuation_decomposition bounded_rename_monomial_mul_var sep analytic_bound_of_arithmetic_data S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := analytic_condition_of_graded_generators D
  obtain ⟨k, w⟩ := (polynomial_sum_range_bound C).full
  obtain ⟨ζ, z, G⟩ := exists_simultaneous_valuation_decomposition D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩⟩
  obtain ⟨al, scale_dominates_trace_sum_mul⟩ := scale_dominates_trace_sum_mul D y cm
  obtain ⟨N₀, Δ, is_compatible_lie_extension, core⟩ := core D y cm.1 al
  obtain ⟨c1, scale_dominates_trace_sum_mul⟩ := scale_dominates_trace_sum_mul N₀ is_compatible_lie_extension
  obtain ⟨c0, analytic_bound_of_arithmetic_data⟩ := analytic_bound_of_arithmetic_data D C c k w ζ z y G cm
  have x1 := mem_of_pow_mem_3 c1 SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  obtain ⟨c2, h2⟩ := (x1.add (mem_of_pow_mem_3 (D.n ^ 2) ((SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.Int_100.const 3).mul (mem_of_pow_mem_3 3 x1)))).add (mem_of_pow_mem_3 c0 (x1.add (SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1.Int_100.const 2)))
  refine ⟨ζ, Fintype.card (FiniteRelationWitnesses C c), G.1, c2, fun Z N polynomial_identity_property_1 n0 h_le_8611 => ?_⟩
  obtain ⟨l, q, O, lp, lie_functional_bound, height_one_prime_weight, lq, q0, h_le_6822, eigenvalue_valuation_eq_of_integral_left_mul, infinite_place_nat_cast_5, fl⟩ := scale_dominates_trace_sum_mul Z N polynomial_identity_property_1 n0 h_le_8611
  obtain ⟨r, p, tendsto_inv_pow_at_top_zero, p1, p2, projection_eq_of_bracket_eq_zero⟩ := analytic_bound_of_arithmetic_data q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z polynomial_identity_property_1
  dsimp only at h2
  have evr_100 : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have blm_100 : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have def_100 := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have aeval_mem_span_of_quotient_span : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (arithmeticAction_1 γ x) i = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have exists_uniform_rank_threshold : ∀ α, D.OrderedFamilyIso D α → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ a, ∀ x ∈ D.X, r * (z * map_polynomial_family_comp C c k α a (arithmeticAction_1 γ x)) =
      (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k) ^ j * (r * (z * map_polynomial_family_comp C c k (α * inv_height_bound_iff_mul_mem γ) a x)) := fun α i γ g a x b => by
    have := (valuation_subring_coordinate_criterion cn (aut γ g) b).1
    rw [((bounded_rename_monomial_mul_var D C c k w α i a).2 γ g x b).2, analytic_on_complex_ball.height_estimate_of_quartic_duplication, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (transform_compatible D.n ℚ), ∀ α, α ∈ 𝒜 ↔ DomainScaleBound D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (eval_int_mv_polynomial (C.θ 3 x)) (r * (z * map_polynomial_family_comp C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_mem_857 : ∀ α ∈ 𝒜, ∀ γ ∈ D.norm_kronecker_eq_mul 3, α * inv_height_bound_iff_mul_mem γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (matrix_action_mem_of_maps_le (aut γ g) b)
    rw [exists_uniform_rank_threshold α ((h𝒜 α).1 h).1.1.1 γ g a x b, eval_weighted_scaling p2 (aeval_mem_span_of_quotient_span γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (aut γ g) b).1))⟩
  refine ⟨l, lp, lie_functional_bound, by omega, height_one_prime_weight, scaled_pair_sum D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * map_polynomial_family_comp C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (intertwining_condition D).smul_mem ((intertwining_condition D).smul_mem
      (bounded_rename_monomial_mul_var D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_mem_857 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, ValuedFieldIntegration.polynomial_valuation_bound_mono p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((bounded_rename_monomial_mul_var D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [exists_uniform_rank_threshold α ((h𝒜 α).1 h).1.1.1 γ g _ x b, aeval_mem_span_of_quotient_span γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (conjugate_period_lattice_criterion G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, transcendence_basis_specialization_step, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, exists_uniform_etale_bound, exists_uniform_adjoint_residual_bound⟩, -, -, exi_145⟩ := m0 D (fib_100.graded_matrix_ring C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨level_correspondence_compatibility_1 D C σ _ _ u _ _ v α β q mk mk' transcendence_basis_specialization_step i d, fun a t b => ?_⟩, ⟨_, _, v, mk', transcendence_basis_specialization_step⟩, fun i a => ?_⟩
    · have lie_word_functional_list := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (fib_100.graded_matrix_ring C).tot (3 * M) _ _ _ u' lie_word_functional_list (dvd_mul_right _ _) exists_uniform_etale_bound t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((exi_145 _ _ _ lie_word_functional_list (dvd_mul_right _ _) ((exists_uniform_adjoint_residual_bound _ lie_word_functional_list _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (eval_int_mv_polynomial (C.θ 3 t')) = eval_int_mv_polynomial fun i => σ (C.θ 3 t' i) from
        RingHom.ext (map_aeval_of_commuting_algebra_maps σ.toRingHom _)] at this
      rw [s2, mul_left_comm, eval_weighted_scaling p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, eval_weighted_scaling p2 (t := C.θ 3 x) (t' := SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [tendsto_inv_pow_at_top_zero.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := norm_lt_one_iff_mem_of_fraction lp eigenvalue_valuation_eq_of_integral_left_mul
  have mem_span_bounded_kernel_vectors := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v infinite_place_nat_cast_5 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) mem_span_bounded_kernel_vectors)) (fun a i j => (lt _).2 (mem_span_bounded_kernel_vectors.trans (b a i j)))
    (fun a h i => (lt _).2 (mem_span_bounded_kernel_vectors.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_mem_857 g ((h𝒜 g).2 ⟨g1, projection_eq_of_bracket_eq_zero g g1 g2⟩) _ (inv_mem δ.2))
  have adjoint_conjugate_bracket_coordinates : ∀ γ, (local_parameter D γ).map σ = local_parameter D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [local_operator_conjugation cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, adjoint_conjugate_bracket_coordinates, adjoint_conjugate_bracket_coordinates]
  exact exists_unimodular_of_eval_independent ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs lift_compatibility_of_intertwining i j

end finite_scale_index.weight_submonoid.root_pairing_trichotomy_2
