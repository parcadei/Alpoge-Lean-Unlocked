import P.MRingComplexityFiltration_M25505
import P.ScaledMulMemFiltration_M32929
import P.ExistsValuationComparisonFamily_M73702
import P.ContDiffAtSmulFderivApply_M38801

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield.ContinuousPolynomialMaps
open Matrix finite_scale_index.L
theorem polynomial_relation_of_integral : hypersurface_size_condition := fun ℓ _ j h => exists_padic_irreducible_polynomial ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : IntegralLieBracket n) {μ : Fin d → transform_compatible d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def weight_lt_of_boundary_bound : IntegralLieBracket (n * d) where
  c p := exists_bounded_integer_kernel_generators (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := structure_matrix_mul L.jac s1 s2 _ _ _ _
theorem adjoint_kernel_identity {u : complex_coordinate_condition d ℤ} (mul_vec_eq_zero_of_det_ne_zero : ∑ k, u k • μ k = 1) (x : complex_coordinate_condition n R) :
    ad (weight_lt_of_boundary_bound L s1 s2) R (is_algebraic_of_mem_adjoin_1 1 (fun k => (u k : R)) *ᵥ x) = exists_bounded_integer_kernel_generators (ad L R x) 1 := kronecker_coordinate_expansion mul_vec_eq_zero_of_det_ne_zero x
theorem trace_pairing_filtration : scaled_mul_mem_filtration (weight_lt_of_boundary_bound L s1 s2) R = exists_bounded_integer_kernel_generators (scaled_mul_mem_filtration L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((exists_bounded_integer_kernel_generators (L.c (eq n d p).1) (μ (eq n d p).2) * exists_bounded_integer_kernel_generators (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [kronecker_one_mul_1, trace_kronecker_1, Int.cast_mul]
  rfl
end
theorem matrix_estimate_of_smooth_continuity : measure_continuity_condition_5 := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring⟩ := exists_integral_matrix_of_real_roots m r
  have pt : ∀ y ∈ homogeneous_system_of_integral_extension D.L, is_algebraic_of_mem_adjoin_1 1 (fun k => (u k : ℝ)) *ᵥ y ∈ homogeneous_system_of_integral_extension (weight_lt_of_boundary_bound D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [adjoint_kernel_identity D.L s1 s2 mul_vec_eq_zero_of_det_ne_zero]
    · rw [pow_three, kronecker_one_mul_1, kronecker_one_mul_1, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (derivation_bound_of_galois _) _
    · rw [kronecker_square_identity, trace_pairing_filtration, kronecker_one_mul_1, mul_one]
      exact neg_pos_def_kronecker h.2 inv_seven_mem_valuation_subring
  refine ⟨⟨_, weight_lt_of_boundary_bound D.L s1 s2, _, pt _ D.mem⟩, is_algebraic_of_mem_adjoin_1 1 u, exists_bounded_integer_kernel_generators 1 w, ⟨fun x => ?_, fun y h => ?_⟩, kronecker_sum_intertwine determinant_product_equations_of_pos,
    ⟨m, (Polynomial.aeval_algHom_apply (triple_iterate_le_of_ack_bound D.n _) w f).trans (by rw [det_102, map_zero])⟩, kronecker_power_mul_vec dominates_ackermann_of_graded_generators⟩
  · show (is_algebraic_of_mem_adjoin_1 1 u).map Int.cast * _ = ad (weight_lt_of_boundary_bound D.L s1 s2) ℚ ((is_algebraic_of_mem_adjoin_1 1 u).map Int.cast *ᵥ x) * (is_algebraic_of_mem_adjoin_1 1 u).map Int.cast
    rw [int_matrix_cast_lift, adjoint_kernel_identity D.L s1 s2 mul_vec_eq_zero_of_det_ne_zero, divisor_data_mul_left_right, tensor_matrix_mul_lift, one_mulVec, one_mul, mul_one]
  · have e : ((is_algebraic_of_mem_adjoin_1 (1 : transform_compatible D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = is_algebraic_of_mem_adjoin_1 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (int_matrix_cast_lift u)
    refine (congrArg (fun M => M *ᵥ y ∈ prime_quotient_substitution_relations (weight_lt_of_boundary_bound D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : complex_coordinate_condition D.n ℝ => is_algebraic_of_mem_adjoin_1 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := homogeneous_system_of_integral_extension (weight_lt_of_boundary_bound D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {R S : Type} [CommRing R] [CommRing S]
theorem map_ad_integral_lie_bracket (f : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem map_ad_intertwining_1 (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine polynomial_expression_bound_map_of_monomials (mulLeftLinearMap _ S (α.map f) ∘ₗ matrix_to_derivation_polynomial L S) (mulRightLinearMap _ S (α.map f) ∘ₗ matrix_to_derivation_polynomial L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, map_ad_integral_lie_bracket] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), ring_hom_comp_single_one_1] at this
theorem map_commute_ad (f : R →+* S) {Ω : transform_compatible n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine polynomial_expression_bound_map_of_monomials (LinearMap.mulRight S (Ω.map f) ∘ₗ matrix_to_derivation_polynomial L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ matrix_to_derivation_polynomial L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, map_ad_integral_lie_bracket, ring_hom_comp_single_one_1] at this
  exact this
theorem adjoint_matrix_mul_vec {T : transform_compatible n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : complex_coordinate_condition n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, b, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem exists_residue_specialization : analytic_map_differential_bound := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, mem_subfield_of_algebraic_sequence⟩ := exists_matrix_power_expansion B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := exists_quartic_duplication_matrix (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((valuation_sum_monomials_le_one f θ).trans z)
    (B.rel.1.natDegree_map _) (aeval_map_int_eq_zero B.rel.2) u1 mem_subfield_of_algebraic_sequence
  have hm := map_ad_intertwining_1 (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := map_commute_ad (Int.castRingHom ℚ_[ℓ]) B.exists_common_valuation_denominator
  have q0 := bracket_quadratic_form_le 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound
  choose P₁ hP using fun k => normal_level_polynomial_bound (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have bounded_relation_complexity_of_section_coordinate : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [ad_add_3, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, ad_add_3, Matrix.add_mul]
    · rw [ad_zero_2, show j ∘ (0 : complex_coordinate_condition D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, ad_zero_2, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, bracket_quadratic_form_le, smul_mulVec, one_mulVec, ad_smul_of_comm_ring, ← mulVec_mulVec, adjoint_matrix_mul_vec fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, definable_formula_exists_arrays, Matrix.smul_mul, Matrix.smul_mul, eva_104 _ _ (hm y).symm (ce _), map_ad_integral_lie_bracket]
  have add_le_mul_add_div : ∀ {A B C : transform_compatible D₁.n ℚ_[ℓ]} {A' B' C' : transform_compatible D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => definable_exists_finite_coefficient_data _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (definable_exists_finite_coefficient_data _ ?_), fun k n => definable_exists_finite_coefficient_data _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => definable_exists_finite_coefficient_data _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.mul_vec_eq_zero_iff_of_intertwining k l n, Matrix.zero_mul]),
    fun k l m x n => add_le_mul_add_div (hP m) (bounded_relation_complexity_of_section_coordinate _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.exists_integral_commutator_expansion k l m _ n)⟩,
    fun U h b combine_algebra_blocks k com_109 => ?_, fun g g₁ a b h k l n => add_le_mul_add_div (hP l) (eva_104 g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, combine_algebra_blocks, rfl⟩ k com_109)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : complex_coordinate_condition D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end finite_scale_index.cross_ratios_in_subfield.ContinuousPolynomialMaps
