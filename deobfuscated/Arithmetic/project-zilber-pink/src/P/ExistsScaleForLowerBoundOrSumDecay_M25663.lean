import P.PrimeConditionOfTorsionUniformization_M53170
import P.ExistsKernelVectorOrBoundedMultiplier_M68345

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open Matrix Polynomial finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.H Complex
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses PadicComplexValuation)
variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {δ : transform_compatible D.n ℚ}
theorem exists_scale_for_lower_bound_or_sum_decay {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) (sp : PolynomialMethods.prime_finset_condition_6.polynomial_relation_condition_16 ℱ) (paired_splitting_comparison : PolynomialMethods.prime_finset_condition_6.intermediate_field_continuity_condition_3 ℱ) (sep : PolynomialMethods.prime_finset_condition_6.integer_polynomial_root_and_separation_bounds ℱ) : PolynomialMethods.M.filtration_even_theta_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) := fun D c 𝔱 R exists_common_pullback_ring => by
  classical
  have b := exists_common_pullback_ring.2.1
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have := exists_common_pullback_ring.1.2.1.1
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, sq, t, P, hP⟩ := sep D 𝔱 c R ⟨exists_common_pullback_ring.1.1, exists_common_pullback_ring.1.2.1⟩ (exists_common_pullback_ring.prime_condition_of_torsion_uniformization sp).2.2.1 ⟨b.1, fun a =>
    (b.2.1 a).trans (forall₂_congr fun a' _ => by rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero])⟩
  have f₀ := sub_one_annihilates_and_commutes_ad b.1.2.2 h3
  have total_degree_X_and_coeff_le_one := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (weighted_projectors_mul_inverse D c b.1.1 δ₀⁻¹ (L.SurjectiveParabolicLieEndomorphism.exi_104 h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (sub_one_annihilates_and_commutes_ad b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  have al : ∀ b ∈ polynomial_relation_of_integral δ₀, PolynomialMethods.is_dependent_over_set (ℱ (ℱ R)) b := fun b m => by
    have e : Polynomial.aeval b δ₀.charpoly = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero δ₀.minpoly_dvd_charpoly (mem_polynomial_relation_iff_aeval_minpoly.1 m)
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, eval_charpoly] at e
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine (paired_splitting_comparison _ (Fin D.n) (show 65536 ≤ ℱ R by omega) ((Fintype.card_fin _).trans_le (by omega))).2 (δ₀.map (algebraMap ℚ ℂ)) b x
      (fun i j => PolynomialMethods.M.exists_bounded_annihilator_rat (sq i j)) x0 ?_
    rw [sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext; simp [mulVec_diagonal]
  have hN : ∀ p (v : PadicComplexValuation p), p.Prime → ¬ p ∣ Nat.factorial (ℱ (ℱ (ℱ R))) → ∀ t ∈ polynomial_relation_of_integral δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (polynomial_relation_of_integral δ₀) (polynomial_relation_of_integral δ₀), t ∈ v.V :=
    fun p v hp n => have l := not_le.1 (mt hp.dvd_factorial.2 n)
      Finset.forall_mem_union.2 ⟨fun t m => PolynomialMethods.M.subgroup_coefficients_at_large_prime (PolynomialMethods.M.eventually_mem_of_is_algebraic (al t m)) hp v, Finset.forall_mem_image₂.2 fun x m y m' =>
        PolynomialMethods.M.subgroup_coefficients_at_large_prime (PolynomialMethods.M.eventually_mem_of_is_algebraic (PolynomialMethods.AckermannBounds_1.dependent_inv (pol_113.dependent_sub (al x m) (al y m')))) hp v⟩
  have := pol_113.factorial_mem_prime_of_log_norm_bound (ℱ (ℱ (ℱ R))) le_rfl
  refine ⟨Nat.factorial (ℱ (ℱ (ℱ R))), δ₀, by omega, ⟨Nat.factorial_pos _, h1, δ₀⁻¹, h4, mul_eq_one_comm.1 i, i, fun k l => ⟨PolynomialMethods.M.factorial_clears_denominator (sq k l).up,
    PolynomialMethods.M.factorial_clears_denominator (pol_113.inst_matrix_inverse_regularity sq (mul_eq_one_comm.1 i) ((Fintype.card_fin _).trans_le (by omega)) (by omega) l k).up⟩⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, mem_subfield_of_algebraic_sequence, _, triple_sub_one_mul_eq_zero⟩ => ⟨sub_one_annihilates_and_commutes_ad b.1.2.2 mem_subfield_of_algebraic_sequence, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp n)
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (mul_inv_eq_one_of_weighted_pullback u)).ne_zero, mem_subfield_of_algebraic_sequence⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (polynomial_relation_of_integral δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (polynomial_relation_of_integral δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (intermediate_field_of_polynomial_hypotheses δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (intermediate_field_of_polynomial_hypotheses δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * intermediate_field_of_polynomial_hypotheses _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((spectral_condition_of_separable_minpoly s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : intermediate_field_of_polynomial_hypotheses (aeval δ₀ Q) *ᵥ z = _ := rat_aeval_mul_vec_of_eigenvector e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, polynomial_mul_vec_eigenvector (A := intermediate_field_of_polynomial_hypotheses δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_integral_eigenvalue_bound total_degree_X_and_coeff_le_one f (hP ▸ polynomial_mul_vec_eigenvector (A := intermediate_field_of_polynomial_hypotheses δ₀) e P) n
  have := triple_sub_one_mul_eq_zero z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.ad_smul_of_comm_ring, smul_mulVec, ← shifted_commutator_sandwich_eq_zero, mul_smul, ← polynomial_mul_vec_eigenvector (A := intermediate_field_of_polynomial_hypotheses δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp
end finite_scale_index.observable_filtration_of_binary_height_bound
