import P.ExistsFiniteLevelTransforms_M89253
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.joint_observable_filtration
open Matrix Module NumberField finite_scale_index.L finite_scale_index.E.ArithmeticCoordinates_2
open W (valuative_differential_condition matrix_sequence_congruence)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
theorem integral_submodule_condition_1 : polynomial_differentiation_condition_1.matrix_measure_condition_1 := fun n => ⟨(1 + (2 * (n * n) + 2) * (n * n)) * 2, fun D X hn s hX => by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (eval_two_relation_of_algebraic_coefficients D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (mul_comm_of_special_dimension D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := det_eq_schur_complement_of_one s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : matrix_sequence_congruence D = eval_two_relation_of_algebraic_coefficients D.L ℚ := Set.ext fun _ => chain_matrix_conditions_iff_descends.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* transform_compatible D.n ℚ), ∀ ω, ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨eval_two_relation_of_algebraic_coefficients D.L ℚ, f.toField, (eval_two_relation_of_algebraic_coefficients D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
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
  obtain ⟨b, hb⟩ := finitary_prime_condition.EventuallyRingHom.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (eval_two_relation_of_algebraic_coefficients D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (pairing_condition_of_abs_det_le '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((scaled_mul_mem_filtration D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ eval_two_relation_of_algebraic_coefficients D.L ℝ := r ▸ special_dimension_map_mem (m _)
  obtain ⟨P, P', d, u, q, w⟩ := exists_quadratic_lie_separator (Q := D.exists_exponential_summability y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * T := exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mul_vec_pairing_self_adjoint c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (chain_matrix_conditions_iff_descends.1 c y) 2).smul_right (2 : ℝ))
    rw [IsHypersurfacePresentation.exists_exponential_summability, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, q, w, pow_mul]
  refine conjugate_diagonal_quadratic_le u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := exists_embedding_of_diagonal_entry ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast exists_uniform_auxiliary_threshold rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) exists_monic_division_degree_bound)⟩
end finite_scale_index.joint_observable_filtration
