import P.ExistsPositiveTraceRatio_M58780
import P.MRingComplexityFiltration_M47911

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finite_family_element
open Matrix Complex finite_scale_index.IsHypersurfacePresentation

section
variable {n : ℕ} (L : IntegralLieBracket n) {R S : Type} [CommRing R] [CommRing S]
def matrix_to_derivation_polynomial (R : Type) [CommRing R] : complex_coordinate_condition n R →ₗ[R] transform_compatible n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem ad_add_3 (x y : complex_coordinate_condition n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (matrix_to_derivation_polynomial L R) x y
theorem ad_sub_1 (x y : complex_coordinate_condition n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (matrix_to_derivation_polynomial L R) x y
theorem ad_smul_of_comm_ring (c : R) (x : complex_coordinate_condition n R) : ad L R (c • x) = c • ad L R x := map_smul (matrix_to_derivation_polynomial L R) c x
theorem eq_zero_of_ad_eq_zero : ad L R 0 = 0 := map_zero (matrix_to_derivation_polynomial L R)
theorem map_matrix_ad (φ : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem map_commutator_expansion (φ : R →+* S) (x y : complex_coordinate_condition n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← map_matrix_ad]; exact (φ.map_mulVec _ _ i).symm
theorem prod_linear_combinations_eq_det_smul (x y : complex_coordinate_condition n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem exists_section_derivative_matrix (x y : complex_coordinate_condition n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : complex_coordinate_condition n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem bracket_span_le {U U' : RootCorootAxioms n} {W : Submodule ℝ (complex_coordinate_condition n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', cartier_operator_of_perfect_field (ad L ℚ a *ᵥ b) ∈ W) {x y : complex_coordinate_condition n ℝ}
    (hx : x ∈ derivation_residue_set U) (hy : y ∈ derivation_residue_set U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (cartier_operator_of_perfect_field a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (cartier_operator_of_perfect_field a) *ᵥ cartier_operator_of_perfect_field b = cartier_operator_of_perfect_field (ad L ℚ a *ᵥ b) := map_commutator_expansion L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [eq_zero_of_ad_eq_zero, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [ad_add_3, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [ad_smul_of_comm_ring, smul_mulVec]; exact W.smul_mem _ a
theorem derivation_residue_set_mono_1 {U U' : RootCorootAxioms n} (h : U ≤ U') : derivation_residue_set U ≤ derivation_residue_set U' := Submodule.span_mono (Set.image_mono h)
theorem rational_cast_mem_real_span {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℚ} (h : x ∈ U) : cartier_operator_of_perfect_field x ∈ derivation_residue_set U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {u ξ η : complex_coordinate_condition D.n ℂ} {a b : ℂ} {N : ℕ} {v : transform_compatible D.n ℤ}

theorem adjoint_positivity_criterion (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem small_range_sequence_spec (h : D.SmallRangeSequence U y) : D.lie_subspace_compatible U y :=
  ⟨h.1, h.2.1, fun _ hx => bracket_span_le D.L (fun a u b w => rational_cast_mem_real_span (h.2.1 a u b w)) h.2.2 (rational_cast_mem_real_span hx)⟩
theorem ad_stable_of_generators (h : D.lie_subspace_compatible U y) (hx : x ∈ derivation_residue_set U) : ad D.L ℝ y *ᵥ x ∈ derivation_residue_set U :=
  (Submodule.span_le (p := (derivation_residue_set U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem mem_auxiliary_sequence_of_small_range (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (h : D.SmallRangeSequence U y) (hx : D.lie_subspace_compatible U x) : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y := by
  have n1 := small_range_sequence_spec h
  have power_growth_estimate_of_le_pow := (count_le_succ_height_mul_pi D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.exists_common_valuation_denominator U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : derivation_residue_set (U ⊔ D.exists_common_valuation_denominator U) ≤ derivation_residue_set U ⊔ derivation_residue_set (D.exists_common_valuation_denominator U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, rational_cast_mem_real_span p1, _, rational_cast_mem_real_span bracket_quadratic_form_le, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((polynomial_continuity_2 D U y n1).2.1 (U ⊔ D.exists_common_valuation_denominator U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, derivation_residue_set_mono_1 le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', definable_formula_exists_arrays, rfl⟩ := Submodule.mem_sup.1 w'
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, z p p1 q' definable_formula_exists_arrays, prod_linear_combinations_eq_det_smul _ q p', z p' p2 q bracket_quadratic_form_le, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (power_growth_estimate_of_le_pow.2.1 q bracket_quadratic_form_le q' definable_formula_exists_arrays)
  · obtain ⟨p, p1, q, bracket_quadratic_form_le, e⟩ := Submodule.mem_sup.1 (s (rational_cast_mem_real_span w))
    rw [← e, mulVec_add]
    exact add_mem (derivation_residue_set_mono_1 le_sup_left (ad_stable_of_generators n1 p1)) (derivation_residue_set_mono_1 le_sup_right (ad_stable_of_generators power_growth_estimate_of_le_pow bracket_quadratic_form_le))
  · obtain ⟨p, p1, q, bracket_quadratic_form_le, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have definable_formula_exists_arrays : ad D.L ℝ y *ᵥ q = 0 := bracket_span_le D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 bracket_quadratic_form_le
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, definable_formula_exists_arrays, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (adjoint_positivity_criterion h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ ad_stable_of_generators n1 (ad_stable_of_generators n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (derivation_residue_set_mono_1 le_sup_right a2) (derivation_residue_set_mono_1 le_sup_left (sub_mem a1 h.2.2))

def exists_computable_bound (N : ℕ) (v : transform_compatible D.n ℂ) : transform_compatible D.n ℂ := (N : ℂ) • 1 - v

theorem homogeneous_gradient_estimate (v : transform_compatible D.n ℤ) {R : Type} [CommRing R] (x : complex_coordinate_condition D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem mem_subspace_of_annihilated (h : D.HomogeneousMetricData U N v) (e : exists_computable_bound N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ exists_uniform_bound_of_small_sq_integral U := by
  rw [exists_computable_bound, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, homogeneous_gradient_estimate] at e
  rw [← (exists_uniform_bound_of_small_sq_integral U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span 
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩)

theorem cast_matrix_annihilates_block (h : D.HomogeneousMetricData U N v) (hy : D.lie_subspace_compatible U y) (hx : x ∈ derivation_residue_set U) : exists_computable_bound N (v.map Int.cast) *ᵥ block_mem_lie_algebra_iff x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ derivation_residue_set U := by
    rw [hr, homogeneous_gradient_estimate]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩))
  have r2 : ∀ z ∈ derivation_residue_set U, r ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (scaled_mul_mem_filtration D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1)) := by
        rw [hr, homogeneous_gradient_estimate]; ext i; simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, cartier_operator_of_perfect_field, scaled_mul_mem_filtration, of_apply] at this ⊢
      exact_mod_cast this) hz
  have tendsto_inv_pow_at_top_zero : r = 0 := by_contra fun e => ((adjoint_positivity_criterion hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (ad_stable_of_generators hy (ad_stable_of_generators hy r1))))
  rw [exists_computable_bound, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans tendsto_inv_pow_at_top_zero) i
  simp only [mulVec, dotProduct, block_mem_lie_algebra_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem ad_of_real (y : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine y = ofRealHom.mapMatrix (ad D.L ℝ y) := (map_matrix_ad D.L ofRealHom y).symm

theorem cast_matrix_commutes_complex_structure (weighted_projectors_mul_inverse : finite_scale_index.N.zilber_pink_height_bound_13) (hx : x ∈ D.X) (h : D.weighted_witt_matrix_condition (v.map Int.cast) x) :
    exists_computable_bound N (v.map Int.cast) * D.complex_structure_intertwine x = D.complex_structure_intertwine x * exists_computable_bound N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((weighted_projectors_mul_inverse D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.weighted_witt_matrix_condition · x) e).mpr h))
  rw [map_mul, map_mul, e, ← ad_of_real] at this
  rw [exists_computable_bound, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def DifferentialHeightData (y : complex_coordinate_condition D.n ℝ) (a : ℂ) (u : complex_coordinate_condition D.n ℂ) : Prop := D.complex_structure_intertwine y *ᵥ u = a • u

theorem mem_of_coordinate_extension (h : y ∈ D.X) : D.complex_structure_intertwine y * (D.complex_structure_intertwine y * D.complex_structure_intertwine y) = -D.complex_structure_intertwine y := by
  rw [← pow_three, ad_of_real, ← map_pow, (adjoint_positivity_criterion h).1, map_neg]
theorem annihilator_eigenvalue_imaginary (h : y ∈ D.X) : D.complex_structure_intertwine y * D.pm y = -I • D.pm y ∧ D.pm y * D.complex_structure_intertwine y = -I • D.pm y ∧
    D.complex_structure_intertwine y * D.exi_101 y = I • D.exi_101 y := by
  simp only [pm, exi_101, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, mem_of_coordinate_extension h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem projection_mem_negative_imaginary_eigenspace (h : y ∈ D.X) (u : complex_coordinate_condition D.n ℂ) : DifferentialHeightData y (-I) (D.pm y *ᵥ u) := by
  rw [DifferentialHeightData, mulVec_mulVec, (annihilator_eigenvalue_imaginary h).1, smul_mulVec]
theorem differential_height_matrix_apply (h : y ∈ D.X) (u : complex_coordinate_condition D.n ℂ) : DifferentialHeightData y I (D.exi_101 y *ᵥ u) := by
  rw [DifferentialHeightData, mulVec_mulVec, (annihilator_eigenvalue_imaginary h).2.2, smul_mulVec]
theorem DifferentialHeightData.smul (h : DifferentialHeightData y a u) (c : ℂ) : DifferentialHeightData y a (c • u) := by rw [DifferentialHeightData, mulVec_smul, h, smul_comm]
theorem DifferentialHeightData.exi_106 (h : DifferentialHeightData y a u) : DifferentialHeightData y a (-u) := by rw [DifferentialHeightData, mulVec_neg, h, smul_neg]
theorem DifferentialHeightData.pm (h : DifferentialHeightData y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem DifferentialHeightData.shift (h : DifferentialHeightData y a ξ) : D.complex_structure_intertwine y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.complex_structure_intertwine y + a • ad D.L ℂ ξ := by
  rw [← ad_smul_of_comm_ring, ← h, complex_structure_intertwine, exists_section_derivative_matrix, add_sub_cancel]
theorem DifferentialHeightData.exists_integral_commutator_expansion (h : DifferentialHeightData y a ξ) (h' : DifferentialHeightData y b u) : DifferentialHeightData y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [DifferentialHeightData, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem DifferentialHeightData.exists_bounded_local_ideal_expansion (hy : y ∈ D.X) (k : ℤ) (h : DifferentialHeightData y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (mem_of_coordinate_extension hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.complex_structure_intertwine y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem differential_height_at_zero (y : complex_coordinate_condition D.n ℝ) : DifferentialHeightData y 0 (block_mem_lie_algebra_iff y) :=
  (self_eq_neg.1 (prod_linear_combinations_eq_det_smul D.L (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y))).trans (zero_smul ℂ (block_mem_lie_algebra_iff y)).symm

theorem exi_200 (hy : y ∈ D.X) {ζ : complex_coordinate_condition D.n ℂ} (h1 : DifferentialHeightData y (-I) ξ) (h2 : DifferentialHeightData y (-I) η) (h3 : DifferentialHeightData y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : DifferentialHeightData y 0 ((1 + D.complex_structure_intertwine y * D.complex_structure_intertwine y) *ᵥ u) := by
    rw [DifferentialHeightData, mulVec_mulVec, mul_add, mem_of_coordinate_extension hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.complex_structure_intertwine y * D.complex_structure_intertwine y) *ᵥ u + D.pm y *ᵥ u + D.exi_101 y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.complex_structure_intertwine y * D.complex_structure_intertwine y + D.pm y + D.exi_101 y = 1 by rw [IsHypersurfacePresentation.pm, exi_101, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.exists_integral_commutator_expansion (h2.exists_integral_commutator_expansion (h3.exists_integral_commutator_expansion h0))).exists_bounded_local_ideal_expansion hy (-3) (by push_cast; ring) (by norm_num),
    (h1.exists_integral_commutator_expansion (h2.exists_integral_commutator_expansion (h3.exists_integral_commutator_expansion (projection_mem_negative_imaginary_eigenspace hy u)))).exists_bounded_local_ideal_expansion hy (-4) (by push_cast; ring) (by norm_num),
    (h1.exists_integral_commutator_expansion (h2.exists_integral_commutator_expansion (h3.exists_integral_commutator_expansion (differential_height_matrix_apply hy u)))).exists_bounded_local_ideal_expansion hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem exponential_add_of_fixed (hy : y ∈ D.X) (h1 : DifferentialHeightData y (-I) ξ) (h2 : DifferentialHeightData y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := exists_section_derivative_matrix D.L η ξ
  rw [(h2.exists_integral_commutator_expansion h1).exists_bounded_local_ideal_expansion hy (-2) (by push_cast; ring) (by norm_num), eq_zero_of_ad_eq_zero, eq_comm, sub_eq_zero] at c
  simp only [e2, ad_add_3, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    exi_200 hy h1 h1 h2, exi_200 hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem e_neg_mul_of_eigenvector (hy : y ∈ D.X) (h : DifferentialHeightData y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← exponential_add_of_fixed hy h.exi_106 h, ← exponential_add_of_fixed hy h h.exi_106, neg_add_cancel, add_neg_cancel]
  simp [e2, eq_zero_of_ad_eq_zero]
theorem quadratic_exp_mul_vec (ξ u : complex_coordinate_condition D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem exponential_mul_base_point (h : DifferentialHeightData y (-I) ξ) : D.e2 ξ *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff y = I • ξ := (prod_linear_combinations_eq_det_smul _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [quadratic_exp_mul_vec, e, mulVec_smul, self_eq_neg.1 (prod_linear_combinations_eq_det_smul D.L ξ ξ), smul_zero, smul_zero, add_zero]

end finite_scale_index.finite_family_element
