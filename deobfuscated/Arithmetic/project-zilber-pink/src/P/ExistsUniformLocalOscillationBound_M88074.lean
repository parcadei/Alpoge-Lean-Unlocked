import P.PolynomialExpressionBoundMapOfMonomial_M32854

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open E (Equ_100 compatible_group_actions rational_matrix_point_condition complex_linear_map_of_rational PeriodIsogenyData)
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation)
variable {n m r : ℕ} {L : IntegralLieBracket n} {D₀ D : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D₀ D} {K : Type} [Field K]
variable (L K) in
def homogeneous_gluing_base_change : Subalgebra K (transform_compatible n K) := Subalgebra.centralizer K (eval_two_relation_of_algebraic_coefficients L K)
theorem exists_coeff_norm_iff_branched_fiber {g : transform_compatible n K} : g ∈ homogeneous_gluing_base_change L K ↔ ∀ X ∈ eval_two_relation_of_algebraic_coefficients L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem ad_mem_base_change (x : complex_coordinate_condition n K) : ad L K x ∈ homogeneous_gluing_base_change L K := exists_coeff_norm_iff_branched_fiber.2 fun _ c => (chain_matrix_conditions_iff_descends.1 c x).symm
theorem inverse_mem_of_mul_eq_one {g g' : transform_compatible n K} (h : g ∈ homogeneous_gluing_base_change L K) (i : g * g' = 1) : g' ∈ homogeneous_gluing_base_change L K := exists_coeff_norm_iff_branched_fiber.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← exists_coeff_norm_iff_branched_fiber.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem map_mem_gluing_group {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : transform_compatible n K} (h : g ∈ homogeneous_gluing_base_change L K) : g.map f ∈ homogeneous_gluing_base_change L K' :=
  exists_coeff_norm_iff_branched_fiber.2 fun _ => commute_of_chain_matrix fun ω w => by rw [← map_minpoly_matrix f, ← Matrix.map_mul, ← Matrix.map_mul, exists_coeff_norm_iff_branched_fiber.1 h _ (special_dimension_map_mem w)]
theorem base_change_mem_homogeneous_gluing {g : transform_compatible n ℚ} (h : g ∈ homogeneous_gluing_base_change L ℚ) : minpoly_eq_of_monic_irreducible K g ∈ homogeneous_gluing_base_change L K := map_mem_gluing_group (Rat.castHom K) h
theorem graded_frame_matrix_comparison {l : ℕ} [Fact l.Prime] {g : transform_compatible D.n ℚ_[l]} : ParameterIdentities D g ↔ g ∈ homogeneous_gluing_base_change D.L ℚ_[l] :=
  ⟨fun h => exists_coeff_norm_iff_branched_fiber.2 fun _ => commute_of_chain_matrix fun ω w => h ω (chain_matrix_conditions_iff_descends.1 w), fun h _ w => exists_coeff_norm_iff_branched_fiber.1 h _ (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w))⟩
theorem base_change_iff_commutes {g : transform_compatible D.n ℚ} : g ∈ homogeneous_gluing_base_change D.L ℚ ↔ ∀ ω ∈ W.matrix_sequence_congruence D, g * ω = ω * g := exists_coeff_norm_iff_branched_fiber.trans (forall_congr' fun _ => chain_matrix_conditions_iff_descends.imp .rfl)
theorem eq_zero_of_all_row_pairings_zero {J} (p : J ∈ homogeneous_system_of_integral_extension L) {v : complex_coordinate_condition n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero p) (funext fun i => by simpa using h i)
variable (ι K) in
def eval_tensor_polynomial : InvolutionPreservingRepresentation D₀.n D.n K := (scaled_mul_mem_filtration D₀.L K)⁻¹ * (minpoly_eq_of_monic_irreducible K ι)ᵀ * scaled_mul_mem_filtration D.L K
theorem pairing_adjoint_identity (a v) : a ⬝ᵥ scaled_mul_mem_filtration D₀.L K *ᵥ eval_tensor_polynomial ι K *ᵥ v = (minpoly_eq_of_monic_irreducible K ι *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L K *ᵥ v := by
  rw [eval_tensor_polynomial, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (killing_det_ne_zero D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem conjugate_mem_special_dimension (h : Top.U.rectangular_matrix_condition D₀.L D.L ι) {ω} (c : ω ∈ eval_two_relation_of_algebraic_coefficients D.L K) : eval_tensor_polynomial ι K * ω * minpoly_eq_of_monic_irreducible K ι ∈ eval_two_relation_of_algebraic_coefficients D₀.L K :=
  chain_matrix_conditions_iff_descends.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (eq_zero_of_all_row_pairings_zero D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, pairing_adjoint_identity, (h.derivation_valuation_bound_mono K).exists_integral_commutator_expansion, ad_mul_vec_coordinates c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← ad_skew_adjoint, pairing_adjoint_identity,
      (h.derivation_valuation_bound_mono K).exists_integral_commutator_expansion, ad_skew_adjoint, neg_neg, sub_self])
structure IntegralMatrixLift (ι : ThetaOrbitSeparation D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → transform_compatible D.n ℤ
  x : ∀ j, Fin (m j) → complex_coordinate_condition D₀.n ℤ
  J : InvolutionPreservingRepresentation D.n D₀.n ℤ
  j : fib_100.pairing_condition_of_abs_det_le J = ι
  o : ∀ j k, fib_100.pairing_condition_of_abs_det_le (O j k) ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  lie_hom_of_commutator : Top.U.rectangular_matrix_condition D₀.L D.L ι
theorem determinant_mem_invariant_space {z : transform_compatible D.n ℤ} (h : E.matrix_sequence_congruence D ⊤ z) : fib_100.pairing_condition_of_abs_det_le z ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ := chain_matrix_conditions_iff_descends.2 fun y => by
  have e : ∀ i, fib_100.pairing_condition_of_abs_det_le z * matrix_to_derivation_polynomial D.L ℚ (Pi.single i 1) = matrix_to_derivation_polynomial D.L ℚ (Pi.single i 1) * fib_100.pairing_condition_of_abs_det_le z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, map_matrix_ad] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from residue_operator_single_one i] at this
  rw [ad_eq_structure_matrix, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem nonempty_integral_matrix_lift {X : ℕ} (b : bounded_presentation_embedding D₀ D ι 1 X)
    (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}) : Nonempty (IntegralMatrixLift ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : fib_100.pairing_condition_of_abs_det_le (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => determinant_mem_invariant_space (c j k), fun j => integer_matrix_map_injective (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((int_mul_vec_cast_rat _ _).trans (congrArg _ ((int_mul_vec_cast_rat _ _).trans (congrArg (· *ᵥ _) hj))))
namespace IntegralMatrixLift
variable (t : IntegralMatrixLift ι)
def ex (R : Type) [CommRing R] : transform_compatible D₀.n R →ₗ[R] transform_compatible D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem map_exp_sub_of_intertwines {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : transform_compatible D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem norm_exp_partial_sum_le {l : ℕ} [Fact l.Prime] (g : transform_compatible D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (padic_inv_norm_le_of_dvd (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (padic_value_prime_zpow (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((galois_valuation_estimate (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((padic_inv_norm_le_of_dvd (norm_nonneg g)).1 le_rfl _ _))
theorem homogeneous_gradient_estimate (g : transform_compatible D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, minpoly_eq_of_monic_irreducible K (fib_100.pairing_condition_of_abs_det_le (t.O j k)) *ᵥ minpoly_eq_of_monic_irreducible K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (minpoly_eq_of_monic_irreducible K) t.j]
  have q : ∀ {a b : ℕ} (A : InvolutionPreservingRepresentation a b ℤ), minpoly_eq_of_monic_irreducible K (fib_100.pairing_condition_of_abs_det_le A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem exists_int_of_ex_eq_one_1 : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← map_matrix_mul_vec_1, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : polynomial_base D.n K} (h : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ a, minpoly_eq_of_monic_irreducible K ω *ᵥ minpoly_eq_of_monic_irreducible K ι *ᵥ a ∈ V) (v : complex_coordinate_condition D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.exists_int_of_ex_eq_one_1, homogeneous_gradient_estimate]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : InvolutionPreservingRepresentation D.n r K} (h : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L K, eval_tensor_polynomial ι K * ω * A = eval_tensor_polynomial ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (eq_zero_of_all_row_pairings_zero D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (scaled_mul_mem_filtration D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (minpoly_eq_of_monic_irreducible K ω *ᵥ minpoly_eq_of_monic_irreducible K ι *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [mul_vec_pairing_self_adjoint (special_dimension_map_mem w), ← pairing_adjoint_identity, mulVec_mulVec _ (eval_tensor_polynomial ι K), mulVec_sub, mulVec_mulVec, h _ (special_dimension_map_mem w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem lift_unique_of_jacobian {A B : transform_compatible D.n K} (a : A ∈ homogeneous_gluing_base_change D.L K) (b : B ∈ homogeneous_gluing_base_change D.L K) (e : A * minpoly_eq_of_monic_irreducible K ι = B * minpoly_eq_of_monic_irreducible K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, exists_coeff_norm_iff_branched_fiber.1 a _ (special_dimension_map_mem w), exists_coeff_norm_iff_branched_fiber.1 b _ (special_dimension_map_mem w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : transform_compatible D₀.n K} (h : g ∈ homogeneous_gluing_base_change D₀.L K)
include h
theorem exi_103 {ω} (c : ω ∈ eval_two_relation_of_algebraic_coefficients D.L K) : eval_tensor_polynomial ι K * ω * t.ex K g = g * (eval_tensor_polynomial ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.exists_int_of_ex_eq_one_1]
  rw [← mulVec_mulVec, homogeneous_gradient_estimate, homogeneous_gradient_estimate, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := exists_coeff_norm_iff_branched_fiber.1 h _ (conjugate_mem_special_dimension t.lie_hom_of_commutator (mul_mem c (special_dimension_map_mem (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem extension_intertwines_inclusion : t.ex K g * minpoly_eq_of_monic_irreducible K ι = minpoly_eq_of_monic_irreducible K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.exi_103 h c, Matrix.mul_assoc g, exists_coeff_norm_iff_branched_fiber.1 h _ (conjugate_mem_special_dimension t.lie_hom_of_commutator c), Matrix.mul_assoc]
theorem extension_mem_base_change : t.ex K g ∈ homogeneous_gluing_base_change D.L K := exists_coeff_norm_iff_branched_fiber.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.exi_103 h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.exi_103 h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem exp_ad_and_neg_eq {A} (a : A ∈ homogeneous_gluing_base_change D.L K) (e : A * minpoly_eq_of_monic_irreducible K ι = minpoly_eq_of_monic_irreducible K ι * g) : t.ex K g = A := t.lift_unique_of_jacobian (t.extension_mem_base_change h) a ((t.extension_intertwines_inclusion h).trans e.symm)
theorem exp_mul_of_sq_mul_eq_zero (h' : g' ∈ homogeneous_gluing_base_change D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.exp_ad_and_neg_eq (mul_mem h h') (mul_mem (t.extension_mem_base_change h) (t.extension_mem_base_change h')) (by
    rw [Matrix.mul_assoc, t.extension_intertwines_inclusion h', ← Matrix.mul_assoc, t.extension_intertwines_inclusion h, Matrix.mul_assoc])
omit h in
theorem extend_adjoint (x : complex_coordinate_condition D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (minpoly_eq_of_monic_irreducible K ι *ᵥ x) := t.exp_ad_and_neg_eq (ad_mem_base_change x) (ad_mem_base_change _) (t.lie_hom_of_commutator.derivation_valuation_bound_mono K x).symm
theorem exp_ad_cube_zero_inverse (a : SurjectiveParabolicLieEndomorphism D₀.L g) : SurjectiveParabolicLieEndomorphism D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ matrix_to_derivation_polynomial D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ matrix_to_derivation_polynomial D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := special_dimension_map_mem (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), exists_coeff_norm_iff_branched_fiber.1 (t.extension_mem_base_change h) _ c, ← mulVec_mulVec, ad_rat_cast c, ad_rat_cast c, ← mul_assoc, exists_coeff_norm_iff_branched_fiber.1 (t.extension_mem_base_change h) _ c,
        mulVec_mulVec, t.extension_intertwines_inclusion h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.extend_adjoint, ← t.extend_adjoint, ← t.exp_mul_of_sq_mul_eq_zero h (ad_mem_base_change _),
        ← t.exp_mul_of_sq_mul_eq_zero (ad_mem_base_change _) h, a]
theorem exp_neg_mul_exp (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.exp_mul_of_sq_mul_eq_zero h (inverse_mem_of_mul_eq_one h i), i, exists_int_of_ex_eq_one_1]
omit h
theorem extension_mem_adjoint_algebra {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (minpoly_eq_of_monic_irreducible K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ homogeneous_gluing_base_change D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (ad_mem_base_change a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.extend_adjoint a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, exists_int_of_ex_eq_one_1]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.exp_mul_of_sq_mul_eq_zero (l u) (l v)]; exact mul_mem p q
theorem extension_preserves_bracket_compatibility {l : ℕ} [Fact l.Prime] {g : transform_compatible D₀.n ℚ_[l]} (h : g ∈ homogeneous_gluing_base_change D₀.L ℚ_[l]) (a : local_bracket_compatibility D₀.L g) : local_bracket_compatibility D.L (t.ex _ g) :=
  mem_matrix_subgroup_of_mutual_congruence (t.exp_ad_cube_zero_inverse h a.1.2) (mul_eq_one_comm.1 (t.exp_neg_mul_exp h (product_automorphism_inv a.1).1)) ((padic_inv_norm_le_of_dvd one_pos.le).1 ((t.norm_exp_partial_sum_le _).trans
    ((padic_inv_norm_le_of_dvd one_pos.le).2 a.2.1))) ((padic_inv_norm_le_of_dvd one_pos.le).1 ((t.norm_exp_partial_sum_le _).trans ((padic_inv_norm_le_of_dvd one_pos.le).2 a.2.2)))
include t in
theorem exists_common_valuation_denominator {ω} (w : ω ∈ W.matrix_sequence_congruence D₀) : ∃ ω' ∈ W.matrix_sequence_congruence D, ι * ω = ω' * ι := by
  have h : ω ∈ homogeneous_gluing_base_change D₀.L ℚ := exists_coeff_norm_iff_branched_fiber.2 fun X c => mul_comm_of_special_dimension D₀.mem (chain_matrix_conditions_iff_descends.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ matrix_to_derivation_polynomial D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ matrix_to_derivation_polynomial D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.extension_intertwines_inclusion h).symm⟩
  rw [ad_rat_cast (special_dimension_map_mem c), ← mul_assoc, exists_coeff_norm_iff_branched_fiber.1 (t.extension_mem_base_change h) _ (special_dimension_map_mem c), mul_assoc, mul_assoc, ← t.extend_adjoint, ← t.exp_mul_of_sq_mul_eq_zero h (ad_mem_base_change _),
    ← t.exp_mul_of_sq_mul_eq_zero (ad_mem_base_change _) h, w]
end IntegralMatrixLift
omit [CharZero K]
theorem exists_alg_hom_of_same_relations {α α' : transform_compatible D.n ℚ} (a : SurjectiveParabolicLieEndomorphism D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : aeval_eq_zero_iff_of_prime_relation α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (maps_to_substitution_relations (α := exists_positive_trace_ratio α) (fun _ => (parabolic_automorphism_map (Rat.castHom ℝ) a).homogeneous_system_of_integral_extension
    ((matrix_transform_mul_1 α α').symm.trans ((congrArg exists_positive_trace_ratio i).trans trace_ratio_one))) ((connectedComponentIn_eq h).le u))⟩
end finite_scale_index.E7
