import P.ExistsRescaledParameterBounds_M63861
import P.PowMulMemOfSpanMulLe_M64728
import P.ExistsAdjoinCoeffsOfValuationCover_M03054
import P.ExistsUniformLocalOscillationBound_M89269
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.DifferentialHeightData_M07810
import P.ExistsResidueSpecialization_M20525

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open Matrix Module Complex finite_scale_index.L finite_scale_index.Top.U
open has_prescribed_valuation_exponents (InvariantTensorStabilizer definable_coordinate_bounds)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
variable {n : ℕ} {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {U V : RootCorootAxioms D.n} {a b : complex_coordinate_condition D.n ℂ}

theorem det_mul_coordinate_mem {R : Subring ℂ} {G : transform_compatible n ℤ} {e : ℂ} {w : complex_coordinate_condition n ℂ} (h : ∀ i, e * (G.map (Int.cast : ℤ → ℂ) *ᵥ w) i ∈ R) (i) :
    e * G.det * w i ∈ R := by
  have : G.adjugate.map (Int.castRingHom ℂ) *ᵥ G.map (Int.castRingHom ℂ) *ᵥ w = (G.det : ℂ) • w := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, ← RingHom.mapMatrix_apply, map_zsmul, map_one, smul_mulVec, one_mulVec,
      Int.cast_smul_eq_zsmul]
  rw [mul_assoc, show (G.det : ℂ) * w i = _ from (congrFun this i).symm, mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem R _) (h j)
def power_series_evaluation_condition {ν : AbsoluteValue ℂ ℝ} (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν) : Subring ℂ where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (ν.map_mul _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := ν.map_one.le
  add_mem' a b := (nonarchimedean_sum_le_one_mul _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
theorem den_coprime_of_mem_valuation_ring {p : ℕ} (v : Pad_200 p) {t : ℚ} (h : v.ν t ≤ 1) : t.den.Coprime p := ((Nat.Prime.coprime_iff_not_dvd v.hp.1).2 fun ⟨s, e⟩ => by
  have u := Top.AbsoluteValueExtension.exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v) (t := t.num) fun d => v.hp.1.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes t.reduced (Int.natCast_dvd.1 d) ⟨s, e⟩)
  rw [show (t.num : ℂ) = p * (s * t) by rw [← mul_assoc, ← Nat.cast_mul, ← e]; exact_mod_cast t.den_mul_eq_num.symm, map_mul] at u
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) ((power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).mul_mem (natCast_mem (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul) s) h)).trans_lt (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v)).ne u).symm
theorem scaled_ball_mean_le_integral (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {η : transform_compatible n ℚ} {H : transform_compatible n ℂ} (s : (minpoly ℚ η).Separable) (u : ∀ a ∈ definable_coordinate_bounds η, ‖a‖ = 1) {p p' j : ℕ}
    (v : Pad_200 p) (v' : Pad_200 p') (h : ∀ a ∈ definable_coordinate_bounds η, v.ν (p * a) ≤ 1) (h' : ∀ a ∈ definable_coordinate_bounds η, v'.ν (p' * a) ≤ 1) {A : transform_compatible n ℤ}
    (hA : A.map (Int.cast : ℤ → ℂ) = ((p * p' : ℕ) : ℂ) ^ j • η.map (Rat.cast : ℚ → ℂ)) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, η.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) :
    ∃ E : ℤ, E ≠ 0 ∧ E.natAbs ≤ ((p * p' * 2) ^ n) ^ n ∧ ∀ i k, E * H i k ∈ IteratedIdealBounds (p * p') := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ∈ definable_coordinate_bounds η := ⟨_, fun _ => ((minpoly ℚ η).rootSet_finite ℂ).mem_toFinset⟩
  have eq_zero_of_forall_lie_eq_zero : T.card ≤ n := by
    rw [← Set.ncard_coe_finset, show (T : Set ℂ) = definable_coordinate_bounds η from Set.ext hT]
    exact (Polynomial.ncard_rootSet_le _ ℂ).trans ((Polynomial.natDegree_le_of_dvd η.minpoly_dvd_charpoly
      η.charpoly_monic.ne_zero).trans_eq (η.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)))
  have t : ∀ a ∈ T, a ∈ IteratedIdealBounds (p * p') := fun a m =>
    let ⟨z, z0, w⟩ := mem_eval_image_iff.1 ((hT a).1 m); ⟨j, valuation_sum_monomials_le_one ⟨z, z0, by rw [hA, smul_mulVec, w, smul_smul]⟩⟩
  have l := polynomial_growth_and_local_extension s (fun a m => (hT a).2 (mem_eval_image_iff.2 m)) t (fun i k => ⟨j, (congrArg (IsIntegral ℤ) (congrFun₂ hA i k)).mp
    (isIntegral_intCast _)⟩) (p * p') e
  have m : ∀ R : Subring ℂ, (∀ a ∈ T, ((p * p' : ℕ) : ℂ) * a ∈ R) → ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b)) ∈ R :=
    fun R h => prod_mem fun a m => prod_mem fun b m' => mul_sub (α := ℂ) _ a b ▸ sub_mem (h a m) (h b (Finset.mem_of_mem_erase m'))
  have q0 := mul_pos v.hp.1.pos v'.hp.1.pos
  obtain ⟨r, hr⟩ := analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2 (c := ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b))) fun σ => by
    have w : ∀ a, a ∈ T ↔ σ a ∈ T := fun a => by
      rw [hT, hT]; exact ⟨has_prescribed_valuation_exponents.factorization_residue_coordinates σ, fun m => σ.symm_apply_apply a ▸ has_prescribed_valuation_exponents.factorization_residue_coordinates σ.symm m⟩
    simp only [map_prod]
    exact Finset.prod_equiv σ.toEquiv w fun a _ => Finset.prod_equiv σ.toEquiv (fun b => by simp [← w]) fun b _ => by simp
  have d := factorial_mul_entry_integral (hr ▸ m _ fun a b => mul_mem (natCast_mem _ _) (t a b)) (Nat.Coprime.mul_right
    (den_coprime_of_mem_valuation_ring v (hr ▸ m (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul) fun a b => by
      rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h a ((hT a).1 b)) (natCast_mem _ _)))
    (den_coprime_of_mem_valuation_ring v' (hr ▸ m (power_series_evaluation_condition v'.nonarchimedean_sum_le_one_mul) fun a b => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h' a ((hT a).1 b)))))
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hr
  refine ⟨r.num, Int.cast_ne_zero (α := ℂ).1 (hr ▸ Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b m =>
    mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)), ?_, hr ▸ l⟩
  have k : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (B : ℕ), 0 < B → S.card ≤ n → (∀ a ∈ S, ‖f a‖ ≤ B) → ‖∏ a ∈ S, f a‖ ≤ (B ^ n : ℕ) :=
    fun S f B b c g => by
      rw [norm_prod, Nat.cast_pow]
      refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.2 b) c)
      rw [← Finset.prod_const]
      gcongr with a m
      exact g a m
  have := k T _ _ (by positivity) eq_zero_of_forall_lie_eq_zero fun a m => k (T.erase a) (fun b => ((p * p' : ℕ) : ℂ) * (a - b)) (p * p' * 2) (by positivity)
    (Finset.card_erase_le.trans eq_zero_of_forall_lie_eq_zero) fun b m' => by
      rw [norm_mul, norm_natCast, Nat.cast_mul (p * p')]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
        rw [u a ((hT a).1 m), u b ((hT b).1 (Finset.mem_of_mem_erase m'))]; norm_num)) (Nat.cast_nonneg _)
  rw [← hr, norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this

def transfer_derivation_bounds (x : complex_coordinate_condition n ℝ) (σ : InvariantTensorStabilizer) : complex_coordinate_condition n ℂ := σ ∘ (I • block_mem_lie_algebra_iff x)
theorem corrected_block_galois_map (σ : InvariantTensorStabilizer) : ad D.L ℂ (transfer_derivation_bounds x σ) = σ.toRingHom.mapMatrix (corrected_block_apply D.L (block_mem_lie_algebra_iff x)) := by
  rw [corrected_block_apply, ← ad_smul_of_comm_ring]; exact (H.AlgebraicFunctions.map_matrix_ad σ.toRingHom (I • block_mem_lie_algebra_iff x)).symm
theorem adjoint_cube_eq_self (h : x ∈ D.X) (σ : InvariantTensorStabilizer) : ad D.L ℂ (transfer_derivation_bounds x σ) * ad D.L ℂ (transfer_derivation_bounds x σ) * ad D.L ℂ (transfer_derivation_bounds x σ) = ad D.L ℂ (transfer_derivation_bounds x σ) := by
  rw [corrected_block_galois_map, ← map_mul, ← map_mul]; exact congrArg _ (coordinate_condition_of_mem (local_approximation_bound.mem_homogeneous_system h))
theorem section_value_mem_ring (h : x ∈ derivation_residue_set U) (σ : InvariantTensorStabilizer) : transfer_derivation_bounds x σ ∈ exists_uniform_bound_of_small_sq_integral U := mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap ∘ₗ
  LinearMap.mulLeft ℚ I ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)
theorem complexification_mem_subspace {u} (h : u ∈ U) : exists_homogeneous_polynomial_over_algebra ℂ u ∈ exists_uniform_bound_of_small_sq_integral U := Submodule.subset_span ⟨u, h, rfl⟩
theorem commutator_mem_scalar_extension (h : ∀ u ∈ U, ∀ v ∈ V, ad D.L ℚ u *ᵥ v = 0) (m : a ∈ exists_uniform_bound_of_small_sq_integral U) (m' : b ∈ exists_uniform_bound_of_small_sq_integral V) : ad D.L ℂ a *ᵥ b = 0 := by
  have k : ∀ {W : RootCorootAxioms D.n} {a b}, (∀ v ∈ W, ad D.L ℂ a *ᵥ exists_homogeneous_polynomial_over_algebra ℂ v = 0) → b ∈ exists_uniform_bound_of_small_sq_integral W → ad D.L ℂ a *ᵥ b = 0 := fun {W a b} e c =>
    Submodule.span_le (p := LinearMap.ker (ad D.L ℂ a).mulVecLin).2 (Set.forall_mem_image.2 e) c
  refine k (fun v c => ?_) m'
  rw [ad_mul_vec_eq_neg_swap, k (fun u d => ?_) m, neg_zero]
  rw [ad_mul_vec_eq_neg_swap, ad_base_change_1, rat_matrix_mul_vec_scalar_extension, h u d v c, neg_eq_zero]
  exact funext fun _ => Rat.cast_zero
theorem adjoint_commutator_estimate (h : ad D.L ℂ a *ᵥ b = 0) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  sub_eq_zero.1 ((ad_mul_vec_eq_commutator a b).symm.trans (by rw [h, ad_zero_2]))
theorem filtration_base_change : scaled_mul_mem_filtration D.L ℂ = minpoly_eq_of_monic_irreducible ℂ (scaled_mul_mem_filtration D.L ℚ) := Matrix.ext fun i j => by simp [scaled_mul_mem_filtration, minpoly_eq_of_monic_irreducible]
theorem scaled_filtration_matrix_cast : scaled_mul_mem_filtration D.L ℂ = (scaled_mul_mem_filtration D.L ℤ).map Int.cast := Matrix.ext fun i j => by simp [scaled_mul_mem_filtration]
theorem pairing_eq_zero_on_span {S : Set (complex_coordinate_condition D.n ℂ)} (h : ∀ u ∈ S, a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ u = 0) (m : b ∈ Submodule.span ℂ S) : a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b = 0 :=
  (toBilin'_apply' _ _ _).symm.trans (Submodule.span_le (p := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℂ) a)).2
    (fun u c => (toBilin'_apply' _ _ _).trans (h u c)) m)
theorem lie_pairing_eq_zero {w} (h : ∀ u ∈ U, w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ u = 0) (m : b ∈ exists_uniform_bound_of_small_sq_integral U) : exists_homogeneous_polynomial_over_algebra ℂ w ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b = 0 :=
  pairing_eq_zero_on_span (Set.forall_mem_image.2 fun u c => show _ ⬝ᵥ _ *ᵥ exists_homogeneous_polynomial_over_algebra ℂ u = _ by
    rw [filtration_base_change, rat_matrix_mul_vec_scalar_extension, ← Rat.cast_zero, ← h u c]; simp [exists_homogeneous_polynomial_over_algebra, dotProduct]) m
theorem eq_zero_of_pairing_vanishes_2 (h : D.lie_subspace_compatible U y) (m : b ∈ exists_uniform_bound_of_small_sq_integral U) (o : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, b ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ a = 0) : b = 0 := funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (local_approximation_bound.eq_zero_of_residue_pairings h (mem_cell_iff_scaled_bounds.1 m φ) fun u c => by
    have := congrArg φ (o _ (complexification_mem_subspace c))
    rw [filtration_base_change, rat_matrix_mul_vec_scalar_extension, map_zero] at this
    simpa only [dotProduct, exists_homogeneous_polynomial_over_algebra, map_sum, mul_comm (b _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm _ (φ _),
      Function.comp_apply] using this) i
theorem ad_int_cast (u : complex_coordinate_condition D.n ℤ) : ad D.L ℂ (exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u)) = (ad D.L ℤ u).map Int.cast :=
  ((H.AlgebraicFunctions.map_matrix_ad (Int.castRingHom ℂ) u).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))).symm
theorem coordinate_single_eq_single (i : Fin n) : exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) = Pi.single i 1 := funext fun j => by
  by_cases d : j = i <;> simp [exists_homogeneous_polynomial_over_algebra, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, d]
theorem complex_pairing_identity {N : ℕ} {u u' : complex_coordinate_condition D.n ℤ} (h : ∀ z ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z = 0) (m : b ∈ exists_uniform_bound_of_small_sq_integral U) :
    N * (exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b) = exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b := by
  have := lie_pairing_eq_zero h m
  rwa [show exists_homogeneous_polynomial_over_algebra ℂ ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') = (N : ℂ) • exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u) - exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') from funext fun _ => by simp [exists_homogeneous_polynomial_over_algebra],
    sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
theorem evaluated_matrix_inverse (D : IsHypersurfacePresentation) : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℂ) D.mem (by rw [scaled_filtration_matrix_cast, ← Int.cast_det, z, Int.cast_zero])

variable (c : D.complex_matrix_function_condition x)
include c
theorem ad_mul_comm (m : a ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x)) (m' : b ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x)) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  adjoint_commutator_estimate (commutator_mem_scalar_extension (fun u d v e => c.2.le (Submodule.subset_span ⟨u, d, v, e, rfl⟩)) m m')
theorem rational_matrix_bound_base (σ : InvariantTensorStabilizer) : transfer_derivation_bounds x σ ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) := section_value_mem_ring (small_range_sequence_of_det c.1).2.2 σ
theorem weighted_submodule_le_span : exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) ≤ Submodule.span ℂ (Set.range (transfer_derivation_bounds x)) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (I • block_mem_lie_algebra_iff x))) := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).mul (H.AlgebraicFunctions.is_integral_block_coordinate c i))
  have : D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule x ⊓ ((Submodule.span ℂ (Set.range (transfer_derivation_bounds x))).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) :=
    sInf_le ⟨fun u d v e => bot_le (α := RootCorootAxioms D.n) (c.2.le (Submodule.subset_span ⟨u, d.1, v, e.1, rfl⟩)),
      mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 (small_range_sequence_of_det c.1).2.2 φ, (congrArg (· ∈ Submodule.span ℂ (Set.range (transfer_derivation_bounds x)))
        (funext fun i => by simp [block_mem_lie_algebra_iff])).mp (bounded_generated_family_transfer (z := I • block_mem_lie_algebra_iff x) _ (ext' _)
          (fun i => IntermediateField.subset_adjoin ℚ (Set.range (I • block_mem_lie_algebra_iff x)) ⟨i, rfl⟩) (φ ∘ₗ imLm.restrictScalars ℚ))⟩⟩
  exact Submodule.span_le.2 (Set.forall_mem_image.2 fun u d => (this d).2)
theorem is_transcendence_basis_sum_elim : ∃ s ≤ D.n, ∃ τ : Fin s → InvariantTensorStabilizer, LinearIndependent ℂ (transfer_derivation_bounds x ∘ τ) ∧ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) ≤ Submodule.span ℂ (Set.range (transfer_derivation_bounds x ∘ τ)) ∧
    ∀ b ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), (∀ i, transfer_derivation_bounds x (τ i) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b = 0) → b = 0 := by
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (transfer_derivation_bounds x))
  choose τ hτ using f1
  obtain rfl : transfer_derivation_bounds x ∘ τ = f := funext hτ
  have := (weighted_submodule_le_span c).trans f2.ge
  exact ⟨_, (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ), τ, map_ring_bifiltration_exp_mul_exp, this, fun b m o => eq_zero_of_pairing_vanishes_2 (lie_compatible_of_small_range (small_range_sequence_of_det c.1)) m
    fun a d => pairing_eq_zero_on_span (Set.forall_mem_range.2 fun i => (scaled_pairing_comm _ _).trans (o i)) (this d)⟩
theorem sum_100 (σ τ : InvariantTensorStabilizer) : ∃ t : ℤ, |t| ≤ D.n ∧ transfer_derivation_bounds x σ ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ transfer_derivation_bounds x τ = t :=
  dot_killing_mul_vec_eq_trace_2 (transfer_derivation_bounds x σ) (transfer_derivation_bounds x τ) ▸ translated_fraction_normalization (adjoint_cube_eq_self c.1 σ) (adjoint_cube_eq_self c.1 τ) (ad_mul_comm c (rational_matrix_bound_base c σ) (rational_matrix_bound_base c τ))
theorem exists_stable_bounded_residue_set : (Set.range (transfer_derivation_bounds x)).Finite ∧ (Set.range (transfer_derivation_bounds x)).ncard ≤ (2 * D.n + 1) ^ D.n := by
  classical
  obtain ⟨s, l, τ, -, -, sp⟩ := is_transcendence_basis_sum_elim c
  choose g g1 g2 using sum_100 c
  have m : Set.MapsTo (fun w i => transfer_derivation_bounds x (τ i) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ w) (Set.range (transfer_derivation_bounds x))
      ((Fintype.piFinset fun _ : Fin s => Finset.Icc (-D.n : ℤ) D.n).image fun t i => (t i : ℂ)) := by
    rintro _ ⟨σ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => g (τ i) σ, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (g1 _ _)),
      funext fun i => (g2 _ _).symm⟩)
  have i : Set.InjOn (fun w i => transfer_derivation_bounds x (τ i) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ w) (Set.range (transfer_derivation_bounds x)) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨ρ, rfl⟩ e
    exact sub_eq_zero.1 (sp _ (sub_mem (rational_matrix_bound_base c σ) (rational_matrix_bound_base c ρ)) fun i => by
      rw [mulVec_sub, dotProduct_sub]; exact sub_eq_zero.2 (congrFun e i))
  refine ⟨(Finset.finite_toSet _).of_injOn m i, (Set.ncard_le_ncard_of_injOn _ m i).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans ?_))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)
variable {N : ℕ} (d : D.subalgebra_compatibility (D.subobject_of_weighted_submodule x) N)
include d
theorem is_integral_scaled_derivation (σ : InvariantTensorStabilizer) (i) : IsIntegral ℤ (N * (scaled_mul_mem_filtration D.L ℤ).det * transfer_derivation_bounds x σ i) :=
  det_mul_coordinate_mem (R := (integralClosure ℤ ℂ).toSubring) (fun j => by
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := d.2 (Pi.single j 1)
    have := complex_pairing_identity mem_subfield_of_algebraic_sequence (rational_matrix_bound_base c σ)
    rw [coordinate_single_eq_single, single_dotProduct, one_mul, scaled_pairing_comm, dot_killing_mul_vec_eq_trace_2] at this
    rw [← scaled_filtration_matrix_cast, this]
    exact scaled_piece_mem_homogeneous_image (adjoint_cube_eq_self c.1 σ) (ad_mul_comm c (rational_matrix_bound_base c σ) (complexification_mem_subspace u1)) fun a e => valuation_sum_monomials_le_one (ad_int_cast u ▸ e)) i
theorem lie_determinant_index_bound : mem_and_fixed_by_compatible_automorphisms {a | ∃ σ i, transfer_derivation_bounds x σ i = a} ((2 * D.n).factorial * (N * (scaled_mul_mem_filtration D.L ℤ).det).natAbs) := by
  refine ⟨mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 d.1.ne') (evaluated_matrix_inverse D))), ?_⟩
  rintro l O σ p v e z _ ⟨ρ, i, rfl⟩
  obtain ⟨s, -, τ, -, -, sp⟩ := is_transcendence_basis_sum_elim c
  refine congrFun (sub_eq_zero.1 (sp _ (sub_mem (rational_matrix_bound_base c (ρ.trans σ)) (rational_matrix_bound_base c ρ)) fun j => ?_)) i
  obtain ⟨t, t1, t2⟩ := sum_100 c (τ j) (ρ.trans σ)
  obtain ⟨t', h_loc_9356, h_loc_18714⟩ := sum_100 c (τ j) ρ
  have i := is_integral_scaled_derivation c d
  rw [← Int.cast_natCast, ← Int.cast_mul] at i
  generalize N * (scaled_mul_mem_filtration D.L ℤ).det = m at *
  have k : transfer_derivation_bounds x (τ j) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ (transfer_derivation_bounds x (ρ.trans σ) - transfer_derivation_bounds x ρ) = (t - t' : ℤ) := by
    rw [mulVec_sub, dotProduct_sub, t2, h_loc_18714, Int.cast_sub]
  have := val_100 O p v (t := m * (m * (t - t'))) (by
    rw [Int.cast_mul, Int.cast_mul, ← k, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul (m : ℂ) (transfer_derivation_bounds x (τ j)), ← smul_dotProduct,
      ← mulVec_smul, dotProduct_mulVec]
    refine O.valuation.map_sum_lt one_ne_zero fun a _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (sum_mem fun b _ =>
      mul_mem (mem_valuation_subring_of_is_integral O (i _ b)) (intCast_mem O _)))).trans_lt ?_
    simpa [transfer_derivation_bounds, mul_sub] using successor_submodule_condition e (i ρ a))
  have q := Nat.prime_iff_prime_int.1 p
  have z' : ¬ (l : ℤ) ∣ m := fun w => z ((Int.natCast_dvd.1 w).mul_left _)
  rw [k, Int.eq_zero_of_abs_lt_dvd ((q.dvd_or_dvd ((q.dvd_or_dvd this).resolve_left z')).resolve_left z') (by
    have := not_le.1 fun w => z ((p.dvd_factorial.2 w).mul_right _)
    have := abs_sub t t'
    omega), Int.cast_zero]
theorem den {q : ℕ} (co : N.Coprime q) {E : ℤ} (inverse_matrix_relations : E ≠ 0) (h : ∀ i j, E * corrected_block_apply D.L (block_mem_lie_algebra_iff x) i j ∈ IteratedIdealBounds q) :
    ∃ N' ≤ D.n.factorial * (D.n + 1) ^ D.n * (scaled_mul_mem_filtration D.L ℤ).det.natAbs * E.natAbs ^ 2, D.subalgebra_compatibility (D.subobject_of_weighted_submodule x) N' := by
  obtain ⟨s, l, τ, li, sp, h_exists_141⟩ := is_transcendence_basis_sum_elim c
  choose g g1 g2 using sum_100 c
  have kw : ∀ σ u, E * (exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ transfer_derivation_bounds x σ) ∈ IteratedIdealBounds q := fun σ u => by
    simp only [dot_killing_mul_vec_eq_trace_2, ad_int_cast, corrected_block_galois_map, trace, diag_apply, mul_apply, Finset.mul_sum, mul_left_comm (E : ℂ)]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (intCast_mem _ _) (by simpa using mul_vec_mem_of_symmetry σ (h j i))
  have ww := fun σ => det_mul_coordinate_mem (G := scaled_mul_mem_filtration D.L ℤ) (w := transfer_derivation_bounds x σ) fun j => by
    simpa only [coordinate_single_eq_single, single_dotProduct, one_mul, scaled_filtration_matrix_cast] using kw σ (Pi.single j 1)
  have G : ∀ t i, ((of fun i j => g (τ i) (τ j)).map (Int.cast : ℤ → ℂ) *ᵥ t) i =
      transfer_derivation_bounds x (τ i) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ∑ j, t j • (transfer_derivation_bounds x ∘ τ) j := fun t i => by
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, Function.comp_apply, g2, smul_eq_mul, mul_comm (t _)]
    rfl
  have extend_with_witnesses : |(of fun i j => g (τ i) (τ j)).det| ≤ _ := det_le (abv := AbsoluteValue.abs) fun i j => g1 (τ i) (τ j)
  generalize (of fun i j => g (τ i) (τ j)) = Γ at G extend_with_witnesses
  have period_function_space : Γ.det ≠ 0 := fun z => by
    obtain ⟨t, t0, e⟩ := (exists_mulVec_eq_zero_iff (M := Γ.map (Int.cast : ℤ → ℂ))).2 (by rw [← Int.cast_det, z, Int.cast_zero])
    exact t0 (funext (Fintype.linearIndependent_iff.1 li t (h_exists_141 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (rational_matrix_bound_base c _))
      fun i => (G t i).symm.trans (congrFun e i))))
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  refine ⟨(E * Γ.det * (E * (scaled_mul_mem_filtration D.L ℤ).det)).natAbs, ?_, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero inverse_matrix_relations period_function_space) (mul_ne_zero inverse_matrix_relations (evaluated_matrix_inverse D))),
    fun u => ?_⟩
  · have : Γ.det.natAbs ≤ D.n.factorial * (D.n + 1) ^ D.n := le_trans (by
      rw [Fintype.card_fin, ← Int.natCast_natAbs, nsmul_eq_mul] at extend_with_witnesses; exact_mod_cast extend_with_witnesses) (Nat.mul_le_mul (Nat.factorial_le l)
        ((Nat.pow_le_pow_left D.n.le_succ s).trans (Nat.pow_le_pow_right D.n.succ_pos l)))
    simp only [Int.natAbs_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  obtain ⟨u', u1, mem_subfield_of_algebraic_sequence⟩ := d.2 u
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp (complexification_mem_subspace ((D.subobject_of_weighted_submodule x).smul_mem (N : ℚ)⁻¹ u1)))
  have t1 := det_mul_coordinate_mem (R := IteratedIdealBounds q) (G := Γ) (e := E) (w := t) fun i => by
    rw [G, e, scaled_pairing_comm, show exists_homogeneous_polynomial_over_algebra ℂ ((N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') = (N : ℂ)⁻¹ • exists_homogeneous_polynomial_over_algebra ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') from funext fun _ => by simp [exists_homogeneous_polynomial_over_algebra], smul_dotProduct,
      ← complex_pairing_identity mem_subfield_of_algebraic_sequence (rational_matrix_bound_base c _), smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d.1.ne')]
    exact kw _ u
  have t2 : ∀ i, ((E * Γ.det * (E * (scaled_mul_mem_filtration D.L ℤ).det) : ℤ) : ℂ) * exists_homogeneous_polynomial_over_algebra ℂ ((N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') i ∈ IteratedIdealBounds q := fun i => by
    rw [← e, Finset.sum_apply, Finset.mul_sum]
    exact sum_mem fun j _ => by
      convert mul_mem (t1 j) (ww (τ j) i) using 1
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
  generalize E * Γ.det * (E * (scaled_mul_mem_filtration D.L ℤ).det) = m at t2
  have matrix_submodule_bound_combined : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (((m.natAbs : ℚ) • (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u') i).num) = (m.natAbs : ℚ) • (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u' := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (factorial_mul_entry_integral (q := q) (by
      rw [Nat.cast_natAbs]
      rcases abs_choice m with w | w <;> rw [w]
      · simpa [exists_homogeneous_polynomial_over_algebra] using t2 i
      · simpa [exists_homogeneous_polynomial_over_algebra] using t2 i) (co.coprime_dvd_left (denominator_dvd_support_gap (by
        convert isIntegral_intCast (R := ℤ) (B := ℂ) (m.natAbs * u' i) using 1
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
        simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_mul,
          Int.cast_natCast]
        field_simp))))
  refine ⟨_, matrix_submodule_bound_combined ▸ (D.subobject_of_weighted_submodule x).smul_mem _ ((D.subobject_of_weighted_submodule x).smul_mem _ u1), fun z w => ?_⟩
  rw [matrix_submodule_bound_combined, ← smul_sub, ← inv_smul_smul₀ is_compatible_lie_extension (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u), ← smul_sub, smul_dotProduct, smul_dotProduct, mem_subfield_of_algebraic_sequence z w, smul_zero, smul_zero]
end finite_scale_index.analytic_polynomial_data_condition_1
