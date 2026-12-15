import P.ExistsWitnessOfEquivPullbacks_M12435
import P.CoordinateMapMulVec_M02392
import P.WedgeDerivativePullbackSmul_M76441
import P.MapRingBifiltrationExpMulExp_M82651
import P.OneMatrixAction_M12715
import P.ExistsUniformAuxiliaryThreshold_M41425
import P.ExistsMonicDivisionDegreeBound_M70241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix Complex Module Polynomial NumberField finite_scale_index.L finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open W (valuative_differential_condition matrix_sequence_congruence)
variable {D : IsHypersurfacePresentation}

theorem exists_bounded_conjugate_fields (s : valuative_differential_condition D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* transform_compatible D.n ℚ),
    Set.range ρ = matrix_sequence_congruence D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : transform_compatible D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((scaled_mul_mem_filtration D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (eval_two_relation_of_algebraic_coefficients D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (mul_comm_of_special_dimension D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := det_eq_schur_complement_of_one s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : matrix_sequence_congruence D = eval_two_relation_of_algebraic_coefficients D.L ℚ := Set.ext fun _ => chain_matrix_conditions_iff_descends.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* transform_compatible D.n ℚ), ∀ ω, ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨eval_two_relation_of_algebraic_coefficients D.L ℚ, f.toField, (eval_two_relation_of_algebraic_coefficients D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  let z : transform_compatible D.n ℤ →+* transform_compatible D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have sum_imaginary_smul_eq : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have exists_unimodular_congr_lower_bound_of_diag : z (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun q => killing_det_ne_zero (R := ℚ) D.mem (by rw [← exists_unimodular_congr_lower_bound_of_diag, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((scaled_mul_mem_filtration D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (scaled_mul_mem_filtration D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := exists_integral_trace_representative ρ (sum_imaginary_smul_eq (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, chain_matrix_conditions_iff_descends.1 (m x), mul_assoc, chain_matrix_conditions_iff_descends.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, chain_matrix_conditions_iff_descends.1 (m ξ), mul_assoc, ← ad_rat_cast (m ξ), ← dot_killing_mul_vec_eq_trace_2, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(scaled_mul_mem_filtration D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (scaled_mul_mem_filtration D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have exists_monic_division_degree_bound := Int.natAbs_le_of_dvd_ne_zero (discriminant_dvd_pow_finrank _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ sum_imaginary_smul_eq A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at exists_monic_division_degree_bound
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, exists_monic_division_degree_bound, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (exists_positive_trace_ratio (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := self_adjoint_eigenvalues_real (fiber_matrix_pos_def D.mem) (commutes_with_base_operator (special_dimension_map_mem (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : complex_coordinate_condition D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => sum_mul_vec_smul (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open fib_100.ResidueMatrixSubmodule in
theorem commute_of_commute_ad {M : ℕ} {γ : matrix_transformation_group D.n} (d : 3 ∣ M) (h : γ ∈ D.norm_kronecker_eq_mul M) : ∀ ω ∈ matrix_sequence_congruence D, ω * polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ = polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : transform_compatible D.n ℤ →+* transform_compatible D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from joint_observable_filtration.map_matrix_ad (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((canonical_heights D M).1 γ).1 h
  have k : ∀ z, FiniteReductionBounds (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := conjugate_period_lattice_criterion fib_100.map_ring_bifiltration_exp_mul_exp (fiber_matrix_pos_def D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => fib_100.conjugate_period_lattice_refl) (fun _ _ => γ.mul_inv ▸ fib_100.conjugate_period_lattice_refl) (fib_100.conjugate_period_lattice_of_dvd_1 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨transpose_mul_eq_mul (projector_commutes_ad c) _, _, fun x => by
      rw [mul_assoc, L.SurjectiveParabolicLieEndomorphism.exi_104 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end finite_scale_index.joint_observable_filtration
