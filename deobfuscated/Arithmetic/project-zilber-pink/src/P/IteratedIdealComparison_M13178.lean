import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ProjectiveLineZeroCount_M30974

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining)
open fib_100 (local_conjugacy_of_period_lattice conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem)
open RankedValueSpace.K (generated_le_of_subset)
variable {D : IsHypersurfacePresentation} {n M N Q R p j : ℕ} {γ β : matrix_transformation_group D.n} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {U U' : transform_compatible D.n ℤ}
theorem valuation_bound_of_determinants {b k : ℕ} {z : transform_compatible D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → transform_compatible D.n ℤ} (ha : ∀ i, PolynomialMethods.is_dependent_over_set b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (Y i))) :
    PolynomialMethods.Ab b fun _ V => ∀ N (U : transform_compatible D.n ℤ), FiniteReductionBounds N U → ∀ i j, (exists_ring_realization_of_stabilizer (int_matrix_to_rat U) * z - z * exists_ring_realization_of_stabilizer (int_matrix_to_rat U) : transform_compatible D.n ℂ) i j ∈ Isr_100 V N := by
  replace he : z = ∑ t, a t • exists_ring_realization_of_stabilizer (int_matrix_to_rat (Y t)) := he
  refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.eventual_valuation_forall_1 fun t => PolynomialMethods.M.algebraic_eventually_mem_valuation_ring (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact deriv_mul_eventually (h t) (integer_matrix_entry_relative_derivation (c _ (hY t)) i j)
theorem iterated_ideal_comparison {ℱ : ℕ → ℕ} (f670928 : analytic_matrix_data.idempotent_component_hom) (en : PolynomialMethods.M.idempotent_component_hom ℱ) {R : ℕ} (s₀ : PolynomialMethods.HeightGrowthBounds D R) :
    PolynomialMethods.Ab (ℱ R) fun _ V => ∀ N (U : transform_compatible D.n ℤ), FiniteReductionBounds N U → FilteredCoefficientConditions V N U := by
  obtain ⟨e, contract_wedge, -, -⟩ := f670928 D
  have ce := (analytic_matrix_data.MatrixNorms.conjugate_commutation_criterion contract_wedge).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, h_mem_2286, he₀⟩ := en D R e s₀ contract_wedge
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (Y₀ i)) := he₀
  refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (valuation_bound_of_determinants ha₀ h_mem_2286 he₀) (PolynomialMethods.M.eventual_valuation_forall_1 fun q : _ × _ => PolynomialMethods.M.algebraic_eventually_mem_valuation_ring (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x summand_witt_lift dot_product_ad_eq => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.eq_zero_of_ad_eq_zero D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ block_mem_lie_algebra_iff (e.col k)) (g := 0) ?_ i
    rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero, ← mulVec_single_one]
    have := (contract_wedge.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact dot_product_ad_eq y h
    | zero => rw [show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.ad_zero_2, zero_mulVec]
    | add s t _ _ h h' => rw [show block_mem_lie_algebra_iff (s + t) = block_mem_lie_algebra_iff s + block_mem_lie_algebra_iff t from funext fun _ => Complex.ofReal_add _ _, L.ad_add_3, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show block_mem_lie_algebra_iff (s • t) = (s : ℂ) • block_mem_lie_algebra_iff t from funext fun _ => Complex.ofReal_mul _ _, L.ad_smul_of_comm_ring, smul_mulVec, h, smul_zero])
  have mem_of_differential_valuation := mul_vec_apply_mem (int_matrix_entry_mem U) summand_witt_lift
  refine ⟨exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x - e.map Complex.ofRealHom *ᵥ exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x, fun i => sub_mem (mem_of_differential_valuation i) (mul_vec_apply_mem (fun i k => b (i, k)) mem_of_differential_valuation i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), IsHypersurfacePresentation.complex_structure_intertwine, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y from
      (L.complexify_mul_vec_1 e y).symm.trans (congrArg block_mem_lie_algebra_iff (contract_wedge.1 y h)), sub_self]
  · have := neg_mem (mul_vec_mem_relative_derivation (a N U c) summand_witt_lift i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (exists_ring_realization_of_stabilizer (int_matrix_to_rat U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem polynomial_valuation_of_family {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (g_of_lefschetz_and_symmetric_operators : exists_adjoint_weight_projector) (en : PolynomialMethods.M.idempotent_component_hom ℱ) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) : PolynomialMethods.M.valuative_polynomial_bound_1 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, lie_word_functional_list, is, _, _⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 z₀.sd.1
  refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (iterated_ideal_comparison f670928 en z₀.sd) (eta_100 D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, eta_100⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', legendre_parameter, -⟩ := eta_100 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ y y' u k).1
  have is_compatible_lie_extension := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have entry_condition : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 is_compatible_lie_extension
  have local_pair_relation := Nat.mul_pos M0 entry_condition
  have eventually_one_le_weighted_norm_sq : ∀ {σ y y' u} R, C.GaloisLevelCompatibility σ y y' u → 0 < R → p ^ j ∣ R → FilteredCoefficientConditions V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => conjugate_period_lattice_of_dvd_1 d (tendsto_padic_of_pow_dvd_sub D C _ _ _ _ k z c R r)
  have eventually_residue_span_bound := fun {γ β g g' f} => addition_formula_derivatives (γ := γ) (β := β) (g := g) (g' := g') (f := f) g_of_lefschetz_and_symmetric_operators is M0 lie_word_functional_list k a entry_condition
    (fun g γ h e => (l g).2 ⟨γ, valuation_polynomial_estimate_of_field_hypotheses h, e⟩) legendre_parameter.2.1
  have fx : ∀ f, Ψ f ∈ T.exists_base_coordinates_of_galois_stable_line A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (recursive_weight_bound is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (recursive_weight_bound is).1 hg'
    obtain ⟨β, hβ, c⟩ := exists_conjugate_period_lattice k local_pair_relation lie_word_functional_list (Dvd.intro _ rfl) hγ
    obtain ⟨b, antilinear_part_eq⟩ := exists_matrix_representative_1 o hβ
    have definable_vector_combination := mul_mem (inv_mem hg') ((recursive_weight_bound is).2 ⟨β, hβ, antilinear_part_eq⟩)
    obtain ⟨s, coordinate_row_pairing, w⟩ := coefficient_property_of_finite_expansion (g := g'⁻¹ * b) legendre_parameter.1 legendre_parameter.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [rho_mul_apply, ← eventually_residue_span_bound hγ hβ e antilinear_part_eq c r fun s a => by
        rw [← rho_mul_apply, show s * g = g * (g⁻¹ * s * g) by group, rho_mul_apply, r (g⁻¹ * s * g) (legendre_parameter.2.2.conj_mem' ⟨s, legendre_parameter.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← rho_mul_apply, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (legendre_parameter.2.1 coordinate_row_pairing)) definable_vector_combination) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace coordinate_row_pairing := (exists_polynomial_separating_point (γ := t) l (by rw [map_mul, antilinear_part_eq, inv_mem_atlas_of_nonzero_value, e', ← inv_mem_atlas_of_nonzero_value, ← map_mul, inv_mul_cancel_left])).1 coordinate_row_pairing
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.cyclotomic_exponents_compatible _ _ local_pair_relation d).1
    replace c := conjugate_period_lattice_trans (conjugate_period_lattice_mul co conjugate_period_lattice_refl) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 d c) (conjugate_period_lattice_mul conjugate_period_lattice_refl (is_symm_congr co)))
    rw [e, e', show pairing_condition_of_abs_det_le _ * exists_factorial_unit_threshold_of_std γ = int_matrix_to_rat _ from (map_mul int_matrix_to_rat _ _).symm, show exists_factorial_unit_threshold_of_std γ' * pairing_condition_of_abs_det_le _ = int_matrix_to_rat _ from (map_mul int_matrix_to_rat _ _).symm]
    refine ⟨?_, uniform_polynomial_criterion_transfer (rational_criterion_of_integral (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) c)) (polynomial_criterion_of_matrix_action (eventually_one_le_weighted_norm_sq _ k is_compatible_lie_extension (Dvd.intro_left _ rfl)) γ'.1 coordinate_row_pairing.2)⟩
    choose Z int_109 using conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 (Dvd.intro _ rfl) c) (conjugate_period_lattice_mul (conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := γ'.1))
      (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) (exists_entry_sub_one_eq_mul coordinate_row_pairing.1))) conjugate_period_lattice_refl)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (int_109 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.exists_finite_valuation_neighborhood f
    obtain ⟨A₂, o₂, f₂⟩ := T.exists_finite_valuation_neighborhood (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q entry_condition
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := generated_le_of_subset (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := exists_conjugate_period_lattice k (Nat.mul_pos M0 q') lie_word_functional_list (Dvd.intro _ rfl) hM
    obtain ⟨b, antilinear_part_eq⟩ := exists_matrix_representative_1 o hβ
    exact Ψ.injective ((addition_formula_derivatives g_of_lefschetz_and_symmetric_operators is M0 lie_word_functional_list k a q' (fun g γ h => hQ g γ (generated_le_of_subset (Dvd.intro _ rfl) h)) inf_le_left hM hβ e antilinear_part_eq c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, mem_transport_of_congruent d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (eventually_one_le_weighted_norm_sq _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, antilinear_part_eq⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := generated_le_of_subset (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := exists_conjugate_period_lattice k' local_pair_relation lie_word_functional_list (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := exists_matrix_representative_1 o hγ
    have := r g ((l g).2 ⟨γ, mem_transport_of_congruent (Dvd.intro_left _ rfl) (wf.inv _ local_pair_relation).1 c (eventually_one_le_weighted_norm_sq _ k local_pair_relation ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← eventually_residue_span_bound hγ hM eg e (period_congruence_reverse (wf.inv _ local_pair_relation).1 (wf.inv _ local_pair_relation).2 c) r (this.symm ▸ r), this]
end finite_scale_index.ValuationLinearAlgebra.matrix_height_and_paired_bounds
