import P.NumberFieldCoordinateConditions_M03694
import P.ArithmeticAction_M89826

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.ValuationLinearAlgebra.Q (projection_denominator_iff cyclotomic_exponents_compatible eventually_mem_of_pos dependent_mul galois_theta_div exists_conjugate_period_lattice_2 trace_one_ne_zero_of_finite_extension)
open finite_scale_index.LT.A (B bracket_eq_ad_mul_vec_1 local_parameter not_mem_of_residue_relations local_parameter_mul)
open finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension (linear_map_mem_of_span)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le int_mul_vec_cast_rat integer_matrix_map_injective exists_common_positive_denominator centralizes_rational_vector graded_matrix_ring conjugate_period_lattice_of_dvd_1 is_symm_congr conjugate_period_lattice_trans dvd_mul_vec_sub_1)
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses filtered_action_condition admissible_real_coordinates mem_and_fixed_by_compatible_automorphisms)
open finite_scale_index.Top.IntegralMatrices_2 (matrix_mul_left_cancel_of_injective ker_mul_vec_eq_bot real_mul_vec_injective_of_full_rank representation_cast_eq map_frobenius_matrix_equation)

variable {N M p : ℕ} {D D' : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {x : T.X}
theorem eventually_congruent_conjugates_equal {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    EventuallyRingHom fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, pair_eq_code_of_equality, e⟩ := id h
  refine valuation_condition_and (eventually_mem_of_is_algebraic h) (eventually_ring_hom_mono_1 (eventually_ring_hom_forall fun a : f.rootSet ℂ => eventually_mem_of_is_algebraic ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((dist_le_of_observable_family_close.T.norm_lt_one_iff_mem_of_fraction v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨pair_eq_code_of_equality, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem tower_1 (differential_system_pairing : simultaneous_projective_realization) (C : D.LevelIndexedCoordinateFamily) : ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := differential_system_pairing D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.exists_weighted_pullback_of_iso h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem is_algebraic_eval_of_cartier_image {k : BoundedLieFiltration} (r : m.cartier_image_condition k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (dist_le_of_observable_family_close.T.is_integral_of_mem_all_valuation_subrings_1 fun O h => m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) O
    (m.generated_subring_le (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.is_integral_over_top f))
theorem ratio_range_smul (h : m.WittCoordinateLift V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.common_positive_degree.1.ne (by simpa using m.common_positive_degree.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem projection_smul_2 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.WittCoordinateLift V x)
include is h
theorem exists_normalized_scalar : ∃ x', m.WittCoordinateLift V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := ratio_range_smul h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.map_zeta_ratio_inv_action l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.monomial_degree_condition c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, projection_smul_2 _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, exists_veronese_factorization, -⟩ := is.exists_veronese_factorization
  obtain ⟨s, exists_veronese_factorization⟩ := exists_veronese_factorization x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.map_zeta_ratio_inv_action l _ x).trans (by simp [div_eq_inv_mul]), exists_veronese_factorization, exists_veronese_factorization,
    mul_div_mul_left _ _ fun z => by simp [exists_veronese_factorization, z] at u, ← Finset.prod_div_distrib, trace_one_ne_zero_of_finite_extension]
  exact prod_mem fun _ _ => r _ _
theorem coordinate_factor_identity (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := ratio_range_smul h
  obtain ⟨_, ε, exists_veronese_factorization, -⟩ := is.exists_veronese_factorization
  obtain ⟨s, exists_veronese_factorization⟩ := exists_veronese_factorization x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [exists_veronese_factorization, exists_veronese_factorization, mul_div_mul_left _ _ fun z => by simp [exists_veronese_factorization, z] at u, trace_one_ne_zero_of_finite_extension] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : fib_100.differential_continuity_condition_35) (pc : fib_100.joint_weight_filtration) (sp : fib_100.tagged_matrix_inverse_separation_condition) {α z} (l : Top.AffineLieMorphism D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) σ y u u' M, C.GaloisLevelCompatibility σ y y u → C'.GaloisLevelCompatibility σ (exists_positive_trace_ratio α *ᵥ y + z) (exists_positive_trace_ratio α *ᵥ y + z) u' → 0 < M →
      ConjugatePeriodLattice (M * d) (u' (M * d)) 1 → ConjugatePeriodLattice M (u M) 1 := by
  obtain ⟨⟨U, is_integrally_closed_mv_polynomial_fin, ce, inu_100⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 is_integrally_closed_mv_polynomial_fin.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := exists_common_positive_denominator (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a → B *ᵥ A = (d : ℤ) • a := fun a A u e => integer_matrix_map_injective (by
    rw [int_mul_vec_cast_rat, hB, smul_mulVec, e, rational_embedding_int_smul, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w tez_100 e using fun i => Submodule.mem_sup.1 (is_integrally_closed_mv_polynomial_fin.sup_eq_top.ge (Submodule.mem_top (x := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => fib_100.exists_common_denominator_pair (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have is_compatible_lie_extension := mul_pos M0 (mul_pos d0 n1)
  refine conjugate_period_lattice_trans (cyclotomic_exponents_compatible m M _ is_compatible_lie_extension (Dvd.intro _ rfl)) fun i j => ?_
  have generator_u_ne_zero : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have bound_mono_left : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j) = α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', evr_100, blm_100, def_100, par_102⟩ := commute_local_parameter_pow count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds (pc D D' C C') (anticommutation_of_bounded l (inu_100 y (C.wf _ _ _ _ m).1).1) m m' is_compatible_lie_extension generator_u_ne_zero bound_mono_left
  have shifted_commutator_sandwich_eq_zero := (((C.wf _ _ _ _ m).2.2.2.2 _ is_compatible_lie_extension ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (_ - a j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) from funext fun _ => Int.cast_sub _ _, rational_embedding_int_smul, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (tez_100 j))) i)
  have mul_106 : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := deriv_mul_eventually B (fun s => by
    simpa using dvd_sub (par_102 s) (dvd_mul_vec_sub_1 c (A j) s)) i
  rw [mulVec_sub, q _ _ generator_u_ne_zero bound_mono_left, q _ _ evr_100 blm_100] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add shifted_commutator_sandwich_eq_zero (def_100 i)).mul_left d) mul_106)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert ad_mul_vec_eq_inclusion_mul_ad_mul_projection using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem etale_generator_criterion : theta_integrality_of_even_theta_integrality := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds differential_system_pairing admissible_weight_of_valuation weighted_monomial_mem exists_common_period_mod_ideal lie_generators_eq_smul definable_vector_combination lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, valuation_bound_weighted_family⟩ := triv count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds pc sp l
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing (S.C D')
  obtain ⟨T₁, o₁, m₁, h_loc_17521⟩ := tower_1 differential_system_pairing (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_loc_17521 α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have map_zeta_ratio_inv_action := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, is_compatible_lie_extension, h⟩ := eventually_ring_hom_mono_1 (R' := fun p v => ∀ M ∈ filtered_action_condition D'.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) (valuation_condition_and (valuation_condition_and (valuation_condition_and (eventually_congruent_conjugates_equal z0) (eventually_congruent_conjugates_equal map_zeta_ratio_inv_action))
    (valuation_condition_and (definable_vector_combination D' _ 3 T o m three_pos dvd_rfl is).2 (definable_vector_combination D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_loc_17521).2)) (valuation_condition_and (valuation_condition_and
      (valuation_condition_and (eventually_ring_hom_of_prime_condition (admissible_weight_of_valuation T' m' can)) (eventually_ring_hom_of_prime_condition (weighted_monomial_mem T T' m m' L).1)) (eventually_ring_hom_of_prime_condition (exists_common_period_mod_ideal T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (valuation_condition_and (un S al D' c 𝔱 b).1 (eventually_ring_hom_of_prime_condition (eventually_mem_of_pos D'.n d0)))))
    fun p v hp ⟨⟨⟨pair_eq_code_of_equality, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, exists_common_period_mod_ideal⟩, un, ad⟩ M scaled_different_family k σ y u definable_coordinate_bounds successor_submodule_condition compatible_lift_of_unit_eval mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (homogeneous_relation_matrix v.V).mul_vec_mem_valuation_ring (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [matrix_map_sub, integer_matrix_image_eq_residue, transform_single_one]; exact sub_mem (intCast_mem _ _) (one_entry_mem_subring _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 compatible_lift_of_unit_eval
      obtain ⟨x', exists_specialization_aeval_ne_zero, q, r⟩ := exists_normalized_scalar h_loc_17521 pt
      rw [projection_smul_2] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.dyadic_quadratic_valuation_bound.1, (e.act w).2.2]
      have exists_uniform_valuation_bound_of_is_algebraic := ((lie_generators_eq_smul T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 exists_specialization_aeval_ne_zero
      have rk : m'.cartier_image_condition k w := fun i => ev i ▸ r k.toSubfield definable_coordinate_bounds _
      have fx := exists_common_period_mod_ideal w k σ exists_uniform_valuation_bound_of_is_algebraic rk successor_submodule_condition fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (galois_theta_div three_pos dvd_rfl
        (pair_eq_code_of_equality.2 σ (successor_submodule_condition _ pair_eq_code_of_equality.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w exists_uniform_valuation_bound_of_is_algebraic
      have specialize_integer_variables : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.map_zeta_ratio_inv_action i s _).trans (by rw [(L.ev.2 a 1 _ (m.map_zeta_ratio_inv_action i)).2, s1])
      have filtered_coefficient_height_estimate : o.pr (s • L.l w) = exists_positive_trace_ratio α *ᵥ o₁.pr x + z := by rw [projection_smul_2, pl, q]
      obtain ⟨u', mk', -⟩ := exists_conjugate_period_lattice_2 three_pos dvd_rfl (f1.2 σ (successor_submodule_condition _ f1.1 (map_zeta_ratio_inv_action.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (coordinate_factor_identity is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          specialize_integer_variables i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact valuation_bound_weighted_family _ _ σ _ u u' M mk (filtered_coefficient_height_estimate ▸ mk') scaled_different_family.1 (un _ (dependent_mul scaled_different_family ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (coordinate_factor_identity is s2 (algebraicClosure k ℂ).toSubfield fun i => specialize_integer_variables i ▸ mem_algebraicClosure_iff.2 (is_algebraic_eval_of_cartier_image rk _))
        (fun x r a => successor_submodule_condition x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, is_compatible_lie_extension, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
