import P.LiftResidueArray_M03519
import P.TendstoOfFlatValuationTransfer_M53612
import P.CurvePointVanishingOfFiberHypotheses_M69088

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open Matrix Polynomial finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K finite_scale_index.RankedValueSpace.H Complex
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses PadicComplexValuation)
variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {δ : transform_compatible D.n ℚ}

theorem exists_common_denominator (T : Finset ℂ) (h : ∀ t ∈ T, IsAlgebraic ℚ t) : ∃ N : ℕ, 0 < N ∧ ∀ p (v : PadicComplexValuation p), p.Prime → ¬ p ∣ N → ∀ t ∈ T, t ∈ v.V := by
  choose! y frame_residual i using fun t m => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h t m)).exists_integral_multiple
  refine ⟨∏ t ∈ T, (y t).natAbs, Finset.prod_pos fun t m => Int.natAbs_pos.2 (frame_residual t m), fun p v hp n t m => ?_⟩
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
    n ((Int.natCast_dvd.1 d).trans (Finset.dvd_prod_of_mem _ m))
  obtain ⟨z, q⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i t m).tower_top (A := v.V))
  obtain ⟨w, u⟩ := ((IsLocalRing.isUnit_or_isUnit_of_add_one (a := (a : v.V) * p) (b := b * y t) (by
    exact_mod_cast e)).resolve_left fun u => (v.V.valuation_lt_one_iff _).2 v.lt (isUnit_of_mul_isUnit_right u)).exists_left_inv
  rw [← one_mul t, show (1 : ℂ) = w * (b * y t) from (congrArg Subtype.val u).symm, mul_assoc, mul_assoc, ← zsmul_eq_mul t, ← q]
  exact mul_mem w.2 (mul_mem (intCast_mem _ b) z.2)
theorem sub_one_annihilates_and_commutes_ad (h : c ∈ derivation_residue_set 𝔱) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : trdeg_of_independent_coordinate_polynomials δ c = c := (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) .id)).2
  (Set.forall_mem_image.2 fun a m => funext fun i => ((Rat.castHom ℝ).map_mulVec δ a i).symm.trans (congrArg _ (congrFun (f a m) i))) h
theorem exists_integral_eigenvalue_bound {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {E z μ a} (X : c ∈ D.X) (f : integral_matrix_polynomial_bound.Frame s c E) (e : D.complex_structure_intertwine c *ᵥ z = μ • z) (n : (E *ᵥ z) a ≠ 0) :
    ∃ k : ℤ, I * μ = k ∧ 1 ≤ k + (s.w a : ℕ) := by
  have z0 : z ≠ 0 := fun q => n (by rw [q, mulVec_zero]; rfl)
  have e2 : D.complex_structure_intertwine c ^ 2 *ᵥ z = (μ * μ) • z := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have spe_100 := congrArg (· *ᵥ z) (show D.complex_structure_intertwine c ^ 3 = -D.complex_structure_intertwine c from L.ad_cube_eq_neg (connectedComponentIn_subset _ _ X))
  simp only [pow_succ' _ 2, ← mulVec_mulVec, e2, mulVec_smul, neg_mulVec, e, smul_smul, ← neg_smul] at spe_100
  have r : ∀ P : transform_compatible D.n ℂ, E a ⬝ᵥ P *ᵥ z = E a ᵥ* P ⬝ᵥ z := fun P => dotProduct_mulVec _ _ _
  have w := (s.w a).2
  obtain h | h | h : μ = 0 ∨ μ = I ∨ μ = -I := by
    simp only [← sub_eq_zero (b := I), ← add_eq_zero_iff_eq_neg, ← mul_eq_zero]
    linear_combination smul_left_injective ℂ z0 spe_100 - μ * I_mul_I
  · refine ⟨0, by simp [h], by_contra fun l => n ?_⟩
    have := r (D.pm c)
    rw [(f.2.2.2.2 a).2 (Fin.ext (by simp only [Fin.val_zero]; omega)), IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, e, e2, h] at this
    exact this.symm.trans (by simp)
  · refine ⟨-1, by simp [h], by_contra fun l => n ?_⟩
    have := r (D.exi_101 c)
    rw [(f.2.2.2.2 a).1 (fun q => by rw [q] at l; exact l (by decide)), IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, e, e2, h,
      smul_smul, I_mul_I, ← add_smul, smul_smul, ← neg_smul, zero_dotProduct] at this
    norm_num at this
    exact this
  · exact ⟨1, by simp [h], by omega⟩
theorem exists_kernel_vector_or_bounded_multiplier (sep : has_prescribed_valuation_exponents.integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : filtration_even_theta_condition := fun D c 𝔱 b => by
  classical
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, t, P, hP⟩ := sep D 𝔱 c ⟨b.1, fun a => (b.2.1 a).trans (forall₂_congr fun a' _ => by
    rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero])⟩
  have f₀ := sub_one_annihilates_and_commutes_ad b.1.2.2 h3
  have total_degree_X_and_coeff_le_one := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (weighted_projectors_mul_inverse D c b.1.1 δ₀⁻¹ (L.SurjectiveParabolicLieEndomorphism.exi_104 h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (sub_one_annihilates_and_commutes_ad b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  obtain ⟨d₁, A₁, p1, -, a1⟩ := exists_local_integral_of_valuation_mem (p := 2) ∅ one_pos (α := δ₀) nofun
  obtain ⟨d₂, A₂, p2, -, a2⟩ := exists_local_integral_of_valuation_mem (p := 2) ∅ one_pos (α := δ₀⁻¹) nofun
  have al : ∀ b ∈ polynomial_relation_of_integral δ₀, IsAlgebraic ℚ b := fun b m => ⟨_, algebraic_independent_of_generation _, mem_polynomial_relation_iff_aeval_minpoly.1 m⟩
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_common_denominator (polynomial_relation_of_integral δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (polynomial_relation_of_integral δ₀) (polynomial_relation_of_integral δ₀)) (Finset.forall_mem_union.2 ⟨al,
    Finset.forall_mem_image₂.2 fun x m y m' => ((al x m).sub (al y m')).inv⟩)
  have z : ∀ (k d : ℕ) A (α : transform_compatible D.n ℚ), (d : ℚ) • α = ((1 : ℕ) : ℚ) • multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A → ∃ A, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = ((k * d : ℕ) : ℚ) • α := fun k d A α e =>
    ⟨k • A, by rw [Nat.cast_mul, mul_smul, e]; ext; simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, -nsmul_eq_mul]⟩
  refine ⟨N * d₂ * d₁, δ₀, weighted_pullback_self_iff.2 ⟨by positivity, i, h1, h4, z _ _ _ _ a1, mul_right_comm N d₁ d₂ ▸ z _ _ _ _ a2⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, mem_subfield_of_algebraic_sequence, _, triple_sub_one_mul_eq_zero⟩ => ⟨sub_one_annihilates_and_commutes_ad b.1.2.2 mem_subfield_of_algebraic_sequence, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp fun d => n ((d.mul_right _).mul_right _))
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
