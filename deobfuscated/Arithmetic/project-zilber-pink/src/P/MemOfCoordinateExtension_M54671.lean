import P.ContDiffAtSmulFderivApply_M47527

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)

theorem simultaneous_product_preservation {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.preserves_product_and_polynomial H k ∧ L.preserves_product_and_polynomial H k' := by
  obtain ⟨a, b⟩ := adjoint_sub_eq_smul_imaginary_unit h r
  obtain ⟨a', b'⟩ := adjoint_sub_eq_smul_imaginary_unit (conjugate_tripotent e h) (ope_100 r)
  rw [algebra_transform_conjugate e] at a a'
  rw [algebra_transform_conjugate_1 e] at b b'
  generalize hq : algebra_transform_1 H = q at *
  generalize hr : algebra_transform_2 H = s at *
  simp only [L.preserves_product_and_polynomial, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def BoundedLatticePairs {n : ℕ} (L : IntegralLieBracket n) {A : Type} [CommRing A] (t : A) (q a : transform_compatible n A) (ξ : complex_coordinate_condition n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem linear_coeff_vector_map {n : ℕ} (L : IntegralLieBracket n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (BoundedLatticePairs L t q a ξ) = BoundedLatticePairs L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : transform_compatible n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [BoundedLatticePairs, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, ad_neg_2, map_neg]
  simp only [RingHom.mapMatrix_apply, map_matrix_ad]
theorem quadratic_ad_integral {n : ℕ} {L : IntegralLieBracket n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : integral_family_condition_2 S ξ) :
    LabelledRowArray S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (LabelledRowArray.tendsto_of_flat_valuation_transfer.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((LabelledRowArray.ad x).mul (.ad x)).smul h)

variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {p d d' d'' : ℕ} {v : PadicComplexValuation p} {g g' δ : transform_compatible D.n ℚ} {ξ coordinate_values : complex_coordinate_condition D.n ℂ}
variable (c) in
def hermitian_pairing_eq_twice_norm_sq (g : transform_compatible D.n ℚ) : complex_coordinate_condition D.n ℂ := D.co c (trdeg_of_independent_coordinate_polynomials g c)
theorem valuation_det_le_of_span (m : c ∈ D.X) : valuation_two_family_condition D.L (block_mem_lie_algebra_iff c) := coordinate_condition_of_mem (connectedComponentIn_subset _ _ m)
theorem functional_vanishes_on_subspace (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : corrected_block_apply D.L (block_mem_lie_algebra_iff c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, pm_eq_coordinate_eval, mul_transform_eq_of_cube_eq_self (valuation_det_le_of_span m), ← pm_eq_coordinate_eval, h]
theorem mem_of_coordinate_extension (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((zilber_pink_height_bound_holds_2 D).2.2 c m).2.1 ξ h
theorem e_neg_mul_of_eigenvector (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, ad_neg_2]; exact scaled_matrix_mul_neg_eq_one (mem_of_coordinate_extension m h)
theorem exponential_add_of_fixed (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ coordinate_values = coordinate_values) : D.e2 (ξ + coordinate_values) = D.e2 ξ * D.e2 coordinate_values := by
  have k := congrArg (· *ᵥ coordinate_values) (ad_corrected_block_eq_commutator (L := D.L) (block_mem_lie_algebra_iff c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, functional_vanishes_on_subspace m h, functional_vanishes_on_subspace m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ coordinate_values) (valuation_det_le_of_span m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ coordinate_values = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := ad_mul_vec_eq_commutator (L := D.L) ξ coordinate_values
  rw [z, ad_zero_2, eq_comm, sub_eq_zero] at s
  have a := mem_of_coordinate_extension (ξ := ξ + coordinate_values) m (by rw [mulVec_add, h, h'])
  have b := mem_of_coordinate_extension (ξ := ξ - coordinate_values) m (by rw [mulVec_sub, h, h'])
  have a1 := mem_of_coordinate_extension m h
  have evr_100 := mem_of_coordinate_extension m h'
  rw [ad_add_3] at a
  rw [ad_sub_1] at b
  rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, ad_add_3]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ coordinate_values = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * evr_100 + 4 * A * s + 2 * s * A
  exact scaled_intertwining_add s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem exists_iterate_stable_prime_subset (ch : N.analytic_matrix_condition_17) (m : c ∈ D.X) (h : WeightedPullbackData D D d g) : D.pm c *ᵥ hermitian_pairing_eq_twice_norm_sq c g = hermitian_pairing_eq_twice_norm_sq c g ∧
    (L.preserves_product_and_polynomial (corrected_block_apply D.L (block_mem_lie_algebra_iff c)) (intermediate_field_of_polynomial_hypotheses g⁻¹ * D.e2 (hermitian_pairing_eq_twice_norm_sq c g)) ∧ L.preserves_product_and_polynomial (corrected_block_apply D.L (block_mem_lie_algebra_iff c)) (D.e2 (-hermitian_pairing_eq_twice_norm_sq c g) * intermediate_field_of_polynomial_hypotheses g)) ∧
    (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹) *ᵥ hermitian_pairing_eq_twice_norm_sq c g = (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹) *ᵥ (Complex.I • block_mem_lie_algebra_iff c) ∧ BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (trdeg_of_independent_coordinate_polynomials g c) (h.2.1.2 c m)
  change D.pm c *ᵥ hermitian_pairing_eq_twice_norm_sq c g = hermitian_pairing_eq_twice_norm_sq c g at a
  rw [hypersurface_evaluation_eq, coordinates_action] at b
  rw [pm_eq_coordinate_eval D (trdeg_of_independent_coordinate_polynomials g c), coordinates_action, (height_coordinates_eq_mul_vec h).corrected_block_apply (pullback_factor_mul_inv h), algebra_transform_conjugate (pullback_inverse_mul h), ← pm_eq_coordinate_eval] at e
  have u := (height_coordinates_eq_mul_vec (exists_left_inverse_pullback h)).up (pullback_inverse_mul h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pullback_inverse_mul h, one_mulVec] at u
  have i : intermediate_field_of_polynomial_hypotheses g⁻¹ * D.e2 (hermitian_pairing_eq_twice_norm_sq c g) * (D.e2 (-hermitian_pairing_eq_twice_norm_sq c g) * intermediate_field_of_polynomial_hypotheses g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), e_neg_mul_of_eigenvector m a, one_mul, pullback_inverse_mul h]
  have r := u.rel (valuation_det_le_of_span m)
  rw [show corrected_block_apply D.L ((intermediate_field_of_polynomial_hypotheses g⁻¹ * D.e2 (D.co c (trdeg_of_independent_coordinate_polynomials g c))) *ᵥ block_mem_lie_algebra_iff c) = _ from ((height_coordinates_eq_mul_vec (exists_left_inverse_pullback h)).mul (parabolic_automorphism_of_ad (mem_of_coordinate_extension m a))).corrected_block_apply i _] at r
  have k := simultaneous_product_preservation (valuation_det_le_of_span m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ block_mem_lie_algebra_iff c) k.1.1
    have w := functional_vanishes_on_subspace m a
    rw [corrected_block_apply, smul_mulVec, ad_mul_vec_eq_neg_swap] at w
    have w' : ad D.L ℂ (hermitian_pairing_eq_twice_norm_sq c g) *ᵥ block_mem_lie_algebra_iff c = Complex.I • hermitian_pairing_eq_twice_norm_sq c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ block_mem_lie_algebra_iff c = 0 := by simp [pm_eq_coordinate_eval, algebra_transform_1, corrected_block_apply, smul_mulVec, add_mulVec, ← mulVec_mulVec, ad_mul_vec_self_1]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, IsHypersurfacePresentation.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      ad_mul_vec_self_1, smul_zero, add_zero, zero_mulVec, mulVec_add, ← pm_eq_coordinate_eval] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((intermediate_field_of_polynomial_hypotheses g).det * ·) z
    simp only [BoundedLatticePairs, neg_zero, ad_zero_2, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(pullback_factor_mul_inv h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : transform_compatible D.n ℂ} (t : LabelledRowArray (HermitianLieRepresentation v) T) (y : LabelledRowArray (HermitianLieRepresentation v) Y) (r : LabelledRowArray (HermitianLieRepresentation v) q) (h : integral_family_condition_2 (HermitianLieRepresentation v) coordinate_values)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ coordinate_values) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : integral_family_condition_2 (HermitianLieRepresentation v) ξ := by
  have i := (t.mul r).add (y.mul (LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis r))
  have u := (diagonal_exponent_le_add_one (hermitian_subring_le i.det)).eq_of_not_lt n
  refine i.exists_local_modular_solution (inv_mem_of_valuation_one_1 hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.exi_110 h
theorem exists_common_exceptional_integer (ch : N.analytic_matrix_condition_17) (m : c ∈ D.X) (hp : p.Prime) (h : WeightedPullbackData D D d g) (h' : WeightedPullbackData D D d' g') (r : LabelledRowArray (HermitianLieRepresentation v) (D.pm c))
    (i : integral_family_condition_2 (HermitianLieRepresentation v) (Complex.I • block_mem_lie_algebra_iff c)) (t : 2⁻¹ ∈ HermitianLieRepresentation v) (a : LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses g')) (x : integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c (g' * g)))
    (n : ¬ v.V.valuation (BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses g') (hermitian_pairing_eq_twice_norm_sq c (g' * g))) < 1) : integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c g) := by
  obtain ⟨b, -, e, -⟩ := exists_iterate_stable_prime_subset ch m h
  have k := (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp h' h)).2.1.2.1
  refine solve hp ((r.mul (quadratic_ad_integral t fun i => neg_mem (x i))).mul a) ((LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis r).mul a) r i b ?_ n
  rw [← pm_eq_coordinate_eval, matrix_lift_mul_2] at k
  have : D.pm c * D.e2 (-hermitian_pairing_eq_twice_norm_sq c (g' * g)) * intermediate_field_of_polynomial_hypotheses g' = D.pm c * D.e2 (-hermitian_pairing_eq_twice_norm_sq c (g' * g)) * intermediate_field_of_polynomial_hypotheses g' * intermediate_field_of_polynomial_hypotheses g * (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * intermediate_field_of_polynomial_hypotheses g⁻¹ - D.pm c * D.e2 (-hermitian_pairing_eq_twice_norm_sq c (g' * g)) * intermediate_field_of_polynomial_hypotheses g' * pullback_factor_mul_inv h
  change (D.pm c * D.e2 (-hermitian_pairing_eq_twice_norm_sq c (g' * g)) * intermediate_field_of_polynomial_hypotheses g') *ᵥ _ = (D.pm c * D.e2 (-hermitian_pairing_eq_twice_norm_sq c (g' * g)) * intermediate_field_of_polynomial_hypotheses g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem sta_101 (ch : N.analytic_matrix_condition_17) (m : c ∈ D.X) {S : Subring ℂ} (h : WeightedPullbackData D D d g) (h' : WeightedPullbackData D D d' g') (u : WeightedPullbackData D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, LabelledRowArray S k → L.preserves_product_and_polynomial (corrected_block_apply D.L (block_mem_lie_algebra_iff c)) k → LabelledRowArray S (intermediate_field_of_polynomial_hypotheses δ⁻¹ * k * intermediate_field_of_polynomial_hypotheses δ)) (a : LabelledRowArray S (intermediate_field_of_polynomial_hypotheses g⁻¹)) (a' : LabelledRowArray S (intermediate_field_of_polynomial_hypotheses g'))
    (x : integral_family_condition_2 S (hermitian_pairing_eq_twice_norm_sq c g)) (x' : integral_family_condition_2 S (hermitian_pairing_eq_twice_norm_sq c g')) (z : integral_family_condition_2 S (intermediate_field_of_polynomial_hypotheses δ⁻¹ *ᵥ (-hermitian_pairing_eq_twice_norm_sq c g + hermitian_pairing_eq_twice_norm_sq c g'))) : LabelledRowArray S (intermediate_field_of_polynomial_hypotheses (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := exists_iterate_stable_prime_subset ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := exists_iterate_stable_prime_subset ch m h'
  have := ((k _ (a.mul (quadratic_ad_integral t x)) e).mul (quadratic_ad_integral (L := D.L) t z)).mul (k _ ((quadratic_ad_integral t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (intermediate_field_of_polynomial_hypotheses δ⁻¹ *ᵥ (-hermitian_pairing_eq_twice_norm_sq c g + hermitian_pairing_eq_twice_norm_sq c g')) = intermediate_field_of_polynomial_hypotheses δ⁻¹ * (D.e2 (-hermitian_pairing_eq_twice_norm_sq c g) * D.e2 (hermitian_pairing_eq_twice_norm_sq c g')) * intermediate_field_of_polynomial_hypotheses δ := by
    rw [← exponential_add_of_fixed m (by rw [mulVec_neg, b]) b', IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, (height_coordinates_eq_mul_vec (exists_left_inverse_pullback u)).adjoint_matrix_eq (pullback_inverse_mul u)]
    simp only [mul_add, add_mul, mul_one, pullback_inverse_mul u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (intermediate_field_of_polynomial_hypotheses δ), pullback_factor_mul_inv u, one_mul]
  change LabelledRowArray S (intermediate_field_of_polynomial_hypotheses δ⁻¹ * (intermediate_field_of_polynomial_hypotheses g⁻¹ * D.e2 _) * intermediate_field_of_polynomial_hypotheses δ * D.e2 _ * (intermediate_field_of_polynomial_hypotheses δ⁻¹ * (D.e2 (-hermitian_pairing_eq_twice_norm_sq c g') * intermediate_field_of_polynomial_hypotheses g') * intermediate_field_of_polynomial_hypotheses δ)) at this
  have l : ∀ {A B : transform_compatible D.n ℂ}, A * B = 1 → ∀ X : transform_compatible D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, matrix_lift_mul_2, mul_assoc, l (pullback_factor_mul_inv u), l (e_neg_mul_of_eigenvector m b), l (e_neg_mul_of_eigenvector m b')] using this

theorem split (partial_derivative_relations : repeated_block_matrix) (b : ContainsSpecialLinear_1 D c 𝔱) : ∃ (E E' : transform_compatible D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ LabelledRowArray Alg_100.toSubalgebra.toSubring E ∧
    LabelledRowArray Alg_100.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ corrected_block_apply D.L (block_mem_lie_algebra_iff c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : PadicComplexValuation p) δ, SelfAdjointLieProjection v c 𝔱 δ → ∃ l : _ → ℂ, intermediate_field_of_polynomial_hypotheses δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := partial_derivative_relations D c 𝔱 b
  let E : transform_compatible D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : transform_compatible D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : LabelledRowArray Alg_100.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ corrected_block_apply D.L (block_mem_lie_algebra_iff c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • block_mem_lie_algebra_iff c) (Submodule.smul_mem _ _ (mem_cell_iff_scaled_bounds.2 fun φ =>
      mem_real_span_of_rational_duals.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [ad_smul_of_comm_ring, ← corrected_block_apply] at h
    have u := congrArg (· *ᵥ e i) (valuation_det_le_of_span b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w tez_100 twm_100 using wt
  refine ⟨E, _, w, i, q, fun a j => q.exists_local_modular_solution (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (Alg_100.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, tez_100, dg _ _ twm_100, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ LabelledRowArray.tendsto_of_flat_valuation_transfer : LabelledRowArray _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (height_coordinates_eq_mul_vec h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (coordinates_action δ _).symm.trans (congrArg block_mem_lie_algebra_iff ((lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [ad_smul_of_comm_ring]; exact twm_100 i) (h' i)⟩
section
variable {E E' : transform_compatible D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (tez_100 : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : corrected_block_apply D.L (block_mem_lie_algebra_iff c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i tez_100 e
theorem factorial_mem_prime_of_log_norm_bound (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ mollify_support_and_fderiv D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [pm_eq_coordinate_eval, e, algebra_transform_conjugate i, algebra_transform_1, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases tez_100 s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.lie_subspace_compatible ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
  have r : (D.pm c).rank ≤ mollify_support_and_fderiv D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => mem_cell_iff_scaled_bounds.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (slice_finrank_eq (n c m))).trans
      ((valuation_bound_le_of_compatible (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : transform_compatible D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : LabelledRowArray v.V.toSubring E) (a' : LabelledRowArray v.V.toSubring E') (h : WeightedPullbackData D D d δ) {l : _ → ℂ}
    (f : intermediate_field_of_polynomial_hypotheses δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    LabelledRowArray v.V.toSubring ((p : ℂ) • intermediate_field_of_polynomial_hypotheses δ) ∧ LabelledRowArray v.V.toSubring ((p : ℂ) • intermediate_field_of_polynomial_hypotheses δ⁻¹) ∧
      ∀ k, LabelledRowArray v.V.toSubring k → L.preserves_product_and_polynomial H k → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses δ⁻¹ * k * intermediate_field_of_polynomial_hypotheses δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    mem_of_valuation_le_one_1 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : intermediate_field_of_polynomial_hypotheses δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (pullback_inverse_mul h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → LabelledRowArray v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := tez_100 x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := tez_100 x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, preserves_product_iff_conjugate i (mul_eq_one_comm.1 i), L.preserves_product_and_polynomial, algebra_transform_1, algebra_transform_2, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show intermediate_field_of_polynomial_hypotheses δ⁻¹ * k * intermediate_field_of_polynomial_hypotheses δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases tez_100 x with r | r | r <;> rcases tez_100 y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem bounded_lattice_pairs_mem {n : ℕ} {L : IntegralLieBracket n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : LabelledRowArray S q) (b : LabelledRowArray S a)
    (x : integral_family_condition_2 S ξ) : BoundedLatticePairs L t q a ξ ∈ S :=
  ((((r.mul (quadratic_ad_integral h fun i => neg_mem (x i))).mul b).mul r).add (((LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis r).mul b).mul (LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis r))).det
theorem one_le_valuation_of_integral_ratios (ch : N.analytic_matrix_condition_17) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → transform_compatible D.n ℚ} (ha : ∀ j, ∃ d, WeightedPullbackData D D d (a j))
    {t : J → ℚ} (h : WeightedPullbackData D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : LabelledRowArray (HermitianLieRepresentation v) (D.pm c)) (i : integral_family_condition_2 (HermitianLieRepresentation v) (Complex.I • block_mem_lie_algebra_iff c)) (bounded_relation_complexity_of_section_coordinate : ∀ j, LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a j)))
    (weierstrass_invariants_and_torsion_mem : LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses g⁻¹)) : ∃ j, integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := exists_determinant_monomial_expansion (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹) (D.pm c) ((1 - D.pm c) * intermediate_field_of_polynomial_hypotheses g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => cont_diff_at_smul_fderiv_apply (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := exists_iterate_stable_prime_subset ch m (weighted_pullback_comp (exists_left_inverse_pullback hj) h)
    rw [Matrix.mul_inv_rev, pullback_inv_inv hj, matrix_lift_mul_2, ← mul_assoc] at e
    exact solve hp ((r.mul weierstrass_invariants_and_torsion_mem).mul (bounded_relation_complexity_of_section_coordinate j)) (((LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis r).mul weierstrass_invariants_and_torsion_mem).mul (bounded_relation_complexity_of_section_coordinate j)) r i b e o⟩ :
      v.V.valuation (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses (a j) * D.pm c + (1 - D.pm c) * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses (a j) * (1 - D.pm c)).det < 1)
  have o := k (intermediate_field_of_polynomial_hypotheses g)
  rw [mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses g), mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses g), pullback_inverse_mul h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (bounded_annihilator_idempotent m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem prime_valuation_bound_holds : prime_valuation_bound := fun ch tor partial_derivative_relations t1 D c 𝔱 M b M0 lie_word_functional_list => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, h_loc_19501, h_loc_2057, tez_100, e, hδ⟩ := split partial_derivative_relations b
  obtain ⟨k, ε, mul_ad_eq_zero_of_weights, f⟩ := factorial_mem_prime_of_log_norm_bound i tez_100 e m
  obtain ⟨J, _, a, Λ, commuting_span_involution_bound⟩ := exists_ring_model_of_galois_rat_func fun (y : {α // ∃ d, WeightedPullbackData D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have exists_subst_hom_preserving_constant : ∀ {S : Subring ℂ}, LabelledRowArray S E → LabelledRowArray S E' → LabelledRowArray S (E.submatrix id ε) ∧ LabelledRowArray S (E'.submatrix ε id) ∧ LabelledRowArray S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ LabelledRowArray.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => BoundedLatticePairs D.L (C 2⁻¹) ((D.pm c).map C) ((intermediate_field_of_polynomial_hypotheses (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [linear_coeff_vector_map]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have definable_formula_exists_arrays : (2 : ℂ)⁻¹ ∈ Alg_100 := Alg_100.inv_mem (natCast_mem _ 2)
  have quadratic_form_eq_neg_trace : LabelledRowArray Alg_100.toSubalgebra.toSubring (scaled_mul_mem_filtration D.L ℂ) := fun _ _ => intCast_mem _ _
  have exists_ring_realization_of_stabilizer : integral_family_condition_2 Alg_100.toSubalgebra.toSubring (Complex.I • block_mem_lie_algebra_iff c) := quadratic_form_eq_neg_trace.exists_local_modular_solution (Alg_100.inv_mem quadratic_form_eq_neg_trace.det) (inv_mul_cancel₀ (killing_det_ne_zero D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2, ad_smul_of_comm_ring, ← corrected_block_apply, e]
    refine sum_mem fun y _ => (LabelledRowArray.ad fun z => ?_).mul ((h_loc_19501.mul fun s t => ?_).mul h_loc_2057) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (tor D c 𝔱 M b M0) (analytic_parametrization_large_primes (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and (eventually_labelled_rows h_loc_19501) (eventually_labelled_rows h_loc_2057)) (analytic_parametrization_and (finite_extension_of_finite_family fun x => algebraic_mem_after_finite_extension (mem_algebraicClosure_iff.1 (exists_ring_realization_of_stabilizer x)))
      (analytic_parametrization_and (algebraic_mem_after_finite_extension (mem_algebraicClosure_iff.1 definable_formula_exists_arrays)) (eventually_labelled_rows (labelled_row_array_rat_cast Λ))))) (finite_extension_of_finite_family fun j => analytic_parametrization_and (analytic_parametrization_and (eventually_labelled_rows (labelled_row_array_rat_cast (a j).1))
        (eventually_labelled_rows (labelled_row_array_rat_cast (a j).1⁻¹))) (eventually_valuation_eq_one_of_algebraic (mem_algebraicClosure_iff.1 (bounded_lattice_pairs_mem definable_formula_exists_arrays (exists_subst_hom_preserving_constant h_loc_19501 h_loc_2057).2.2 (labelled_row_array_rat_cast _) fun _ => zero_mem _))
          (exists_iterate_stable_prime_subset ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, exi_138⟩, ⟨⟨coordinate_matrix_linear_map_2, h_loc_7862⟩, exists_residue_hom, r2, h_arg_1699⟩, bounded_relation_complexity_of_section_coordinate⟩ δ ty => ?_
  obtain ⟨h_arg_6260, h_loc_9297, aeval_eq_zero_iff_of_prime_relation⟩ := exists_subst_hom_preserving_constant coordinate_matrix_linear_map_2 h_loc_7862
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, valuation_specialization_of_integral_generator⟩ := conj i tez_100 e hp (coordinate_matrix_linear_map_2.le hermitian_subring_le) (h_loc_7862.le hermitian_subring_le) hk fl ul
  have := Nat.le_of_dvd M0 lie_word_functional_list
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, weighted_pullback_self one_pos, weighted_pullback_self one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 hk
    exact weighted_pullback_self_iff.2 ⟨hp.pos, h1, h2, h3, exists_matrix_prime_smul hp hk c1, exists_matrix_prime_smul hp (exists_left_inverse_pullback hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, equivalence_of_level_dvd lie_word_functional_list t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := exists_galois_equivariant_injection (v := v) hp
  have cm : ∀ {x}, x ∈ HermitianLieRepresentation v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, hermitian_subring_le h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    bounded_lattice_pairs_mem (cm r2) (fun _ _ => cm (aeval_eq_zero_iff_of_prime_relation _ _)) (fun _ _ => cm ((bounded_relation_complexity_of_section_coordinate j).1.2 _ _)) (LabelledRowArray.exi_110 (fun _ _ => cm (h_arg_6260 _ _)) fun x => ⟨X x, map_X ..⟩)
  have eventually_residue_span_bound : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, submodule_bound_of_compatible_valuations, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := count_1 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (eventually_residue_span_bound j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (bounded_relation_complexity_of_section_coordinate j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → transform_compatible D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, WeightedPullbackData D D d (a' o)) ∧ LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a' o)) ∧ LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, weighted_pullback_self one_pos⟩, labelled_rows_of_weighted_pullback hp p.coprime_one_left (weighted_pullback_self one_pos), labelled_rows_of_weighted_pullback hp p.coprime_one_left (exists_left_inverse_pullback (weighted_pullback_self one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, exists_left_inverse_pullback h⟩, (bounded_relation_complexity_of_section_coordinate j).1.2, (pullback_inv_inv h).symm ▸ (bounded_relation_complexity_of_section_coordinate j).1.1⟩
  let u := fun {ξ} (x : integral_family_condition_2 (HermitianLieRepresentation v) ξ) y => (⟨_, hermitian_subring_le (h_loc_9297.exi_110 x y)⟩ : v.V)
  let ConvexCoordinateChart := fun β (z : Option J × _) => β ∈ matrix_coordinate_polynomial.period_comparison_family D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ WeightedPullbackData D D d η ∧ WeightedPullbackData D D d η' ∧ β * η = η' * δ ∧
    ∃ x : integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ matrix_coordinate_polynomial.period_comparison_family D p M δ, ∃ z ∈ Z, ConvexCoordinateChart β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have unit_equation_ratio_height_le := fun {ξ} (x : integral_family_condition_2 (HermitianLieRepresentation v) ξ) => determinant_product_equations_of_fintype (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := h_loc_9297.exi_110 x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, submodule_bound_of_compatible_valuations]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (cont_diff_at_smul_fderiv_apply t' v.lt)
    by_cases x : integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c (1 * η'))
    · exact ⟨_, (unit_equation_ratio_height_le x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ := one_le_valuation_of_integral_ratios ch m hp (fun j => (a j).2) h' (fun f => (congrFun (commuting_span_involution_bound ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => hermitian_subring_le (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (h_arg_1699 j f) (prod_mem fun _ _ => labelled_rows_of_weighted_pullback hp o h' _ _))) aeval_eq_zero_iff_of_prime_relation exists_residue_hom (fun j => (bounded_relation_complexity_of_section_coordinate j).1.1) (labelled_rows_of_weighted_pullback hp o (exists_left_inverse_pullback h'))
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (unit_equation_ratio_height_le y).2 j ((eventually_residue_span_bound j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ hermitian_pairing_eq_twice_norm_sq c ((a j).1⁻¹ * η') = _ from (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp r h')).1] at n
    exact (one_mul η').symm ▸ exists_common_exceptional_integer ch m hp h' r aeval_eq_zero_iff_of_prime_relation exists_residue_hom r2 (bounded_relation_complexity_of_section_coordinate j).1.2 y n
  have B : ∀ β β' z, ConvexCoordinateChart β z → ConvexCoordinateChart β' z → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, h_loc_1158⟩ := ha z.1
    choose t t1 t2 using fun n => prime_dvd_of_valuation_lt_one_1 hp (sub_mem (h_loc_9297.exi_110 x' n) (h_loc_9297.exi_110 x n)) ((submodule_bound_of_compatible_valuations (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := sta_101 ch m (weighted_pullback_comp r g) (weighted_pullback_comp r g') hk (hermitian_subring_le r2) valuation_specialization_of_integral_generator (by
      rw [Matrix.mul_inv_rev, matrix_lift_mul_2]; exact ((labelled_rows_of_weighted_pullback hp o (exists_left_inverse_pullback g)).mul h_loc_1158).le hermitian_subring_le) (matrix_lift_mul_2 .. ▸ (r1.mul (labelled_rows_of_weighted_pullback hp o' g')).le hermitian_subring_le)
      (fun n => hermitian_subring_le (x n)) (fun n => hermitian_subring_le (x' n)) (by
        rw [neg_add_eq_sub, ← (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp r g)).1, ← (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.exi_110 ((h_arg_6260.le hermitian_subring_le).exi_110 t1))
    have := (((labelled_rows_of_weighted_pullback hp o h).le hermitian_subring_le).mul this).mul ((labelled_rows_of_weighted_pullback hp o' (exists_left_inverse_pullback h')).le hermitian_subring_le)
    rwa [← matrix_lift_mul_2, ← matrix_lift_mul_2, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), inv_mul_of_weighted_pullback r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, mul_inv_eq_one_of_weighted_pullback h, one_mul, mul_assoc, mul_assoc,
      mul_inv_eq_one_of_weighted_pullback h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, ConvexCoordinateChart β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (map_zeta_ratio_inv_action.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos mul_ad_eq_zero_of_weights)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, exists_witness_of_equiv_pullbacks hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (eqv_trans r.1.2.1 (eqv_symm hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
