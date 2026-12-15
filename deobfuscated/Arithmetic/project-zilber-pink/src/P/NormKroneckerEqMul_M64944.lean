import P.ExistsResidueSpecialization_M71452
import P.ExistsQuarticDuplicationMatrix_M01975
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing
variable {Λ : IntegralLieBracketBasis l} {ν μ : Fin l → ℤ}

variable (H R) in
def ModularBranchData : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : transform_compatible n k), Com_101 H w s s' → ∃ a a' : transform_compatible n R, Com_101 H w a a'
theorem Std.exists_factorial_unit_bound (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → SeparatedWeightHypotheses H R ∧ SeparatedWeightBounds H R ∧ ConvexEquivariantParametrization H R ∧ ModularBranchData H R := by
  obtain ⟨c1, c0, h1⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c2, h2⟩ := exists_parametrization_ker_eq_prime (H := H)
  have := (Set.Finite.of_injOn (s := {w : complex_vector_locus l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.ext_on_weights (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose curve_point_vanishing_of_fiber_hypotheses h3 using fun w : {w : complex_vector_locus l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.block_perturbation_estimate w.2
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := Finite.exists_le curve_point_vanishing_of_fiber_hypotheses
  refine ⟨c1 + c2 + integer_ring_criterion_of_saturation, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, exists_transformed_weight h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : integer_ring_criterion_of_saturation ≤ c1 + c2 + integer_ring_criterion_of_saturation))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem SeparatedWeightHypotheses.norm_kronecker_eq_mul (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R) (μ : ConvexEquivariantParametrization H R) {k : Type} [Field k] (φ : R →+* k)
    (exists_factorial_unit_bound : ∀ w (s s' : transform_compatible n k), Com_101 H w s s' → ∃ a a' : transform_compatible n R, Com_101 H w a a') {g g' : transform_compatible n k} (hm : SurjectiveParabolicLieEndomorphism H.L g)
    (e : g * g' = 1) (p : g' ∈ preserves_product_and_polynomial H k Λ) (p' : g' ∈ preserves_product_and_polynomial H k (Λ : Set _)ᶜ) : ∃ w a a', Com_101 H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.exists_weight_subgroup_factorization (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) hm e p p'
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := γ'.exists_right_inverse_mem (mem_group_of_mem_valued_subfield u1)
  obtain ⟨r, -, r2, -⟩ := γ'.exists_right_inverse_mem (mem_group_of_mem_valued_subfield v1)
  choose b hb using γ.exists_uniformization_lattice.base.1
  choose a ha using fun j => binary_lie_comparison_property.exists_ne_zero_in_column (binary_lie_comparison_property.mul_reverse_mul_eq_one (binary_lie_comparison_property.mul_reverse_mul_eq_one triple_sub_one_mul_eq_zero e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mem_group_of_mem_valued_subfield v1) (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_torus z))
  obtain ⟨t, t2, matrix_submodule_bound_combined, -⟩ := γ'.exists_right_inverse_mem t1
  have h2 : Mat_100 H w _ := h1.mul (binary_lie_comparison_property.rational_adjoint_span_of_mem (binary_lie_comparison_property.unit_parameter_mem_torus z))
  have e2 := binary_lie_comparison_property.mul_reverse_mul_eq_one (binary_lie_comparison_property.mul_reverse_mul_eq_one triple_sub_one_mul_eq_zero e) matrix_submodule_bound_combined
  have dot_product_singleton_words := ((γ'.generated_le_weight_submonoid (mem_group_of_mem_valued_subfield u1)).1.mul hm).mul (γ'.generated_le_weight_submonoid t1).1
  rw [← mul_assoc (u * g)] at e2 dot_product_singleton_words
  have spe_100 := mul_eq_one_comm.1 e2
  have s : Com_101 H w _ _ := ⟨e2, dot_product_singleton_words, h2, fun i j c p q => by
    have eventually_eq_of_equal_invariants : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) eventually_eq_of_equal_invariants
    obtain rfl : a c = i := by_contra fun f => ha c (h1.homogeneous_gradient_estimate eventually_eq_of_equal_invariants q _ f)
    rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, p, binary_lie_comparison_property.unit_product_single, hz]⟩
  obtain ⟨d, d', s'⟩ := exists_factorial_unit_bound w _ _ s
  refine ⟨w, d, d', s', (Com_101.lift_unique_of_jacobian (δ.map φ) (exists_transformed_weight h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have valuation_specialization_of_integral_generator : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ preserves_product_and_polynomial H k Λ := fun a _ b => mul_vec_mem_weight_submodule (γ'.generated_le_weight_submonoid a).2 b (binary_lie_comparison_property.presentation_add_mem Λ)
  have := mul_mem (mul_mem_group_of_weight_map (δ.map φ) (dot_product_singleton_words.exi_104 e2) spe_100 (h2.exi_104 e2) (exists_transformed_weight (h2.exi_104 e2) spe_100) (fun b f => by
    obtain ⟨a, ha⟩ := binary_lie_comparison_property.exists_ne_zero_in_column spe_100 b
    exact not_not.1 (mt (h2.exi_104 e2 a b) ha) ▸ by_contra fun z => ha (off_diagonal_corner_vanishing.1 (mul_mem (valuation_specialization_of_integral_generator t2) (mul_mem p (valuation_specialization_of_integral_generator mem_subfield_of_algebraic_sequence))) a b z f)) mem_subfield_of_algebraic_sequence) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), matrix_submodule_bound_combined, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 triple_sub_one_mul_eq_zero, one_mul] at this
theorem exists_theta_addition_numerator {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : RegularPrimeEndomorphism p φ)
include w
theorem RegularPrimeEndomorphism.exists_adjoin_coeffs_of_valuation_cover {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.exists_residue_specialization.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem RegularPrimeEndomorphism.admissible_ray_of_local_bounds (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.exists_residue_specialization.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.exists_residue_specialization.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.exists_residue_specialization.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, map_zeta_ratio_inv_action, y, determinant_product_equations_of_fintype⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * determinant_product_equations_of_fintype⟩
end
theorem determinant_equations_of_frame (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : period_coordinate_list.continuous_measure_bound_1 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.exists_factorial_unit_bound
  refine (LocalUnitEstimates.exists_normal_closure_valuations exists_bounded_degree_coefficients s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := regular_prime_endomorphism exists_bounded_degree_coefficients e
  have γ := (hc e.W (w.exists_adjoin_coeffs_of_valuation_cover (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 mem_subfield_of_algebraic_sequence => ?_, exists_theta_addition_numerator ⟨fun x x' => ∃ g : transform_compatible e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      period_coordinate_list.integral_exponent_matrix p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z map_zeta_ratio_inv_action y determinant_product_equations_of_fintype using fun a b => w.admissible_ray_of_local_bounds (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.valuation_ring_endomorphism a b - g a b)
    obtain ⟨g', -, -, lift_compatibility_of_intertwining⟩ := γ.exists_right_inverse_mem g1
    have norm_sq_mul_pow_le_sum_of_squares : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.exists_uniformization_lattice.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * period_coordinate_list.integral_exponent_matrix p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [period_coordinate_list.integral_exponent_matrix, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, wed_100⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (period_coordinate_list.integral_exponent_matrix p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.exists_residue_specialization.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (norm_sq_mul_pow_le_sum_of_squares k)).1, fun k => (abs_le.1 (norm_sq_mul_pow_le_sum_of_squares k)).2⟩, fun a b => ⟨z a b, map_zeta_ratio_inv_action a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [wed_100, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', lift_compatibility_of_intertwining, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (determinant_product_equations_of_fintype a b)))
  exact co e.W (.id _) e.valuation_ring_endomorphism N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (mem_subfield_of_algebraic_sequence a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end finite_scale_index.growth_subalgebra
