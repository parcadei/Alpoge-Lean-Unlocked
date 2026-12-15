import P.TrdegOfIndependentCoordinatePolynomial_M49080
import P.MRingComplexityFiltration_M47911

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset
variable {n : ℕ} {L : IntegralLieBracket n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def corrected_block_apply (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def valuation_two_family_condition (c : Fin n → ℂ) : Prop := corrected_block_apply L c * corrected_block_apply L c * corrected_block_apply L c = corrected_block_apply L c
variable (L) in
def bounded_lattice_pairs_of_mem (c v : Fin n → ℂ) : Prop := algebra_transform_2 (corrected_block_apply L c) *ᵥ v = v

theorem coordinate_condition_of_mem {y : Fin n → ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) : valuation_two_family_condition L (block_mem_lie_algebra_iff y) := by
  rw [valuation_two_family_condition, ← pow_three', corrected_block_apply, smul_pow, ad_cube_eq_neg h, I_pow_three, neg_smul_neg]
theorem corrected_block_square (c : Fin n → ℂ) : corrected_block_apply L c * corrected_block_apply L c = -ad L ℂ c ^ 2 := by
  rw [corrected_block_apply, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem pm_eq_coordinate_eval (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.pm y = algebra_transform_1 (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) := by
  rw [algebra_transform_1, corrected_block_square, ← sub_eq_add_neg]; rfl
theorem hypersurface_evaluation_eq (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.exi_101 y = algebra_transform_2 (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) := by
  rw [algebra_transform_2, corrected_block_square, ← neg_add', smul_neg, add_comm]; rfl
theorem filtration_split_iff (D : IsHypersurfacePresentation) (v : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : D.weighted_witt_matrix_condition v y ↔ preserves_product_and_polynomial (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) v := by
  rw [IsHypersurfacePresentation.weighted_witt_matrix_condition, pm_eq_coordinate_eval, hypersurface_evaluation_eq]; rfl
theorem ad_corrected_block_eq_commutator (c w : Fin n → ℂ) : ad L ℂ (corrected_block_apply L c *ᵥ w) = corrected_block_apply L c * ad L ℂ w - ad L ℂ w * corrected_block_apply L c := by
  rw [corrected_block_apply, smul_mulVec, ad_smul_of_comm_ring, ad_mul_vec_eq_commutator, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem bounded_lattice_pairs_of_mem.wt (h : valuation_two_family_condition L c) {v : Fin n → ℂ} (u : bounded_lattice_pairs_of_mem L c v) : corrected_block_apply L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, mul_transform_eq_neg h, neg_mulVec, u]
theorem bounded_lattice_pairs_of_mem.add {v w : Fin n → ℂ} (u : bounded_lattice_pairs_of_mem L c v) (u' : bounded_lattice_pairs_of_mem L c w) : bounded_lattice_pairs_of_mem L c (v + w) := by rw [bounded_lattice_pairs_of_mem, mulVec_add, u, u']
theorem bounded_lattice_pairs_of_mem.fg_adjoin_and_is_transcendence_basis {v w : Fin n → ℂ} (u : bounded_lattice_pairs_of_mem L c v) (u' : bounded_lattice_pairs_of_mem L c w) : bounded_lattice_pairs_of_mem L c (v - w) := by rw [bounded_lattice_pairs_of_mem, mulVec_sub, u, u']
theorem bounded_lattice_pairs_of_mem.rel (h : valuation_two_family_condition L c) (u : bounded_lattice_pairs_of_mem L c (c - c')) : corrected_block_apply L c * corrected_block_apply L c' - corrected_block_apply L c' * corrected_block_apply L c = corrected_block_apply L c - corrected_block_apply L c' := by
  have e := ad_corrected_block_eq_commutator (L := L) c (c - c')
  rw [u.wt h, ad_neg_2, ad_sub_1] at e
  simp only [corrected_block_apply] at e ⊢
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem bounded_lattice_pairs_of_mem.sta_101 (h : valuation_two_family_condition L c) (h' : valuation_two_family_condition L c') (u : bounded_lattice_pairs_of_mem L c (c - c')) (v : Fin n → ℂ) : bounded_lattice_pairs_of_mem L c v ↔ bounded_lattice_pairs_of_mem L c' v :=
  ⟨fun k => by rw [bounded_lattice_pairs_of_mem, ← k, mulVec_mulVec, (adjoint_sub_eq_smul_imaginary_unit h (u.rel h)).2],
    fun k => by rw [bounded_lattice_pairs_of_mem, ← k, mulVec_mulVec, (adjoint_sub_eq_smul_imaginary_unit h' (ope_100 (u.rel h))).2]⟩
theorem SurjectiveParabolicLieEndomorphism.corrected_block_apply (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (c : Fin n → ℂ) : corrected_block_apply L (g *ᵥ c) = g * corrected_block_apply L c * g' := by
  rw [finite_scale_index.L.corrected_block_apply, a.adjoint_matrix_eq e, finite_scale_index.L.corrected_block_apply, mul_smul_comm, smul_mul_assoc]
theorem SurjectiveParabolicLieEndomorphism.valuation_det_le_of_span (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (h : valuation_two_family_condition L c) : valuation_two_family_condition L (g *ᵥ c) := by
  rw [valuation_two_family_condition, a.corrected_block_apply e]; exact conjugate_tripotent (mul_eq_one_comm.1 e) h
theorem SurjectiveParabolicLieEndomorphism.up (a : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : bounded_lattice_pairs_of_mem L c v) : bounded_lattice_pairs_of_mem L (g *ᵥ c) (g *ᵥ v) := by
  rw [bounded_lattice_pairs_of_mem, a.corrected_block_apply e, algebra_transform_conjugate_1 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem parabolic_automorphism_of_ad {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : SurjectiveParabolicLieEndomorphism L (scaled_matrix_intertwining (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, ad_zero_2, ad_mul_vec_eq_commutator] at a
  rw [nilpotent_conjugation_expansion h a]
  simp only [scaled_matrix_intertwining, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_add_3, ad_smul_of_comm_ring, ad_mul_vec_eq_commutator]
theorem analytic_eq_zero_of_vanishing {y d : Fin n → ℝ} (h : corrected_block_apply L (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff d = -block_mem_lie_algebra_iff d) : d = 0 := funext fun i => by
  rw [corrected_block_apply, smul_mulVec, ad_complexification, ← complexify_mul_vec_1] at h
  simpa [block_mem_lie_algebra_iff] using congrArg re (congrFun h i)
theorem commute_of_preserves_imaginary_form {A v : Matrix (Fin n) (Fin n) ℝ} (k : preserves_product_and_polynomial (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have mul_vec_eq_zero_of_det_ne_zero : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have shifted_commutator_sandwich_eq_zero := congrArg σ k.1
  have mul_106 := congrArg σ k.2
  simp only [algebra_transform_1, algebra_transform_2, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, mul_vec_eq_zero_of_det_ne_zero] at shifted_commutator_sandwich_eq_zero mul_106
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) mul_106 - ad_mul_vec_eq_inclusion_mul_ad_mul_projection + shifted_commutator_sandwich_eq_zero - scaled_product_le_scaled_sq

theorem exponential_linear_add (D : IsHypersurfacePresentation) (a : D.CompactDomainData) (z z' : Fin a.m → ℂ) : D.e2 (a.complex_linear_combination_1 (z + z')) = D.e2 (a.complex_linear_combination_1 z) * D.e2 (a.complex_linear_combination_1 z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.complex_linear_combination_1 z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, ad_sum_1, ad_smul_of_comm_ring, mp]
  have t : ∀ z z' h_loc_21597, ad D.L ℂ (a.complex_linear_combination_1 z) * ad D.L ℂ (a.complex_linear_combination_1 z') * ad D.L ℂ (a.complex_linear_combination_1 h_loc_21597) = 0 := fun z z' h_loc_21597 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.adjoint_commutator_estimate _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.complex_linear_combination_1 z)) (ad D.L ℂ (a.complex_linear_combination_1 z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, (a.adjoint_commutator_estimate i j i).1, ad_zero_2])
  show scaled_matrix_intertwining _ = scaled_matrix_intertwining _ * scaled_matrix_intertwining _
  rw [← scaled_intertwining_add k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem zilber_pink_height_bound_holds_2 : N.zilber_pink_height_bound_13 := fun D => by
  have valuation_det_le_of_span : ∀ {y}, y ∈ D.X → valuation_two_family_condition D.L (block_mem_lie_algebra_iff y) := fun h => coordinate_condition_of_mem (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.real_pair_transform_condition D g x y ↔ y ∈ D.X ∧ bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) := fun g x y => by
    rw [N.real_pair_transform_condition, hypersurface_evaluation_eq]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (scaled_matrix_mul_neg_eq_one h), parabolic_automorphism_of_ad h⟩, exponential_linear_add D, fun x hx => ?_⟩
  have eventually_one_le_weighted_norm_sq : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (intertwiner_mul_self eventually_one_le_weighted_norm_sq), parabolic_lie_automorphism_affine eventually_one_le_weighted_norm_sq⟩, fun ξ h => ?_,
    fun v k => commute_of_preserves_imaginary_form (by rwa [filtration_split_iff, corrected_block_apply, ad_complexification] at k), fun g y a t => ?_⟩
  · have e := ad_corrected_block_eq_commutator (L := D.L) (block_mem_lie_algebra_iff x) ξ
    rw [show corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, pm_eq_coordinate_eval, mul_transform_eq_of_cube_eq_self (valuation_det_le_of_span hx), ← pm_eq_coordinate_eval, h]] at e
    have c : _ * _ * _ = _ := valuation_det_le_of_span hx
    exact (eventually_plane_integral_estimate (H := -corrected_block_apply D.L (block_mem_lie_algebra_iff x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : SurjectiveParabolicLieEndomorphism D.L g := a.2
  have c' := a2.valuation_det_le_of_span e (valuation_det_le_of_span hx)
  have u := (t.2.sta_101 (valuation_det_le_of_span t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.sta_101 (valuation_det_le_of_span t.1) c' _).2 ((t'.2.sta_101 (valuation_det_le_of_span t'.1) c' _).1 t'.2)).fg_adjoin_and_is_transcendence_basis t.2).wt (valuation_det_le_of_span t.1)
    rw [sub_sub_sub_cancel_right, show block_mem_lie_algebra_iff y' - block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (analytic_eq_zero_of_vanishing this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : SurjectiveParabolicLieEndomorphism D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.sta_101 (valuation_det_le_of_span hy') (a3.valuation_det_le_of_span e' (valuation_det_le_of_span t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.fg_adjoin_and_is_transcendence_basis ((k.sta_101 (valuation_det_le_of_span hy') (a3.valuation_det_le_of_span e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [filtration_split_iff, filtration_split_iff, ← preserves_product_iff_conjugate (mul_eq_one_comm.1 e) e, ← a2.corrected_block_apply e]
    exact ⟨preserves_product_and_polynomial.trdeg_of_independent_coordinate_polynomials (valuation_det_le_of_span t.1) c' (t.2.rel (valuation_det_le_of_span t.1)), preserves_product_and_polynomial.trdeg_of_independent_coordinate_polynomials c' (valuation_det_le_of_span t.1) (ope_100 (t.2.rel (valuation_det_le_of_span t.1)))⟩

end finite_scale_index.L
