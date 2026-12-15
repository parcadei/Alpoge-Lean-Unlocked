import P.EvalTwoRelationOfAlgebraicCoefficients_M77925

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.E.ArithmeticCoordinates_2
open Matrix Module finite_scale_index.L finite_scale_index.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {ε : transform_compatible n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev extend_integer_vector (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev pairing_condition_of_abs_det_le (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem map_matrix_ad {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : complex_coordinate_condition n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem minpoly_eq_map_int (A : Matrix (Fin m) (Fin k) ℤ) : minpoly_eq_of_monic_irreducible F (pairing_condition_of_abs_det_le A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem base_change_rat_smul (c : ℚ) (x : complex_coordinate_condition m ℚ) : exists_homogeneous_polynomial_over_algebra F (c • x) = (c : F) • exists_homogeneous_polynomial_over_algebra F x := funext fun _ => Rat.cast_mul _ _
theorem homogeneous_substitution_sub (x y : complex_coordinate_condition m ℚ) : exists_homogeneous_polynomial_over_algebra F (x - y) = exists_homogeneous_polynomial_over_algebra F x - exists_homogeneous_polynomial_over_algebra F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure IntegralLieBracketBasis : Prop where
  cf : ε ∈ eval_two_relation_of_algebraic_coefficients L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (extend_integer_vector F)
  inj : ∀ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = 0 → x = 0
  exists_theta_mem_mul_with_smul_identity : ∀ v : complex_coordinate_condition n (𝓞 F), ∃ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) = ε *ᵥ (extend_integer_vector F ∘ v)
theorem exists_kernel_vector_or_bounded_multiplier (c : ε ∈ eval_two_relation_of_algebraic_coefficients L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ IntegralLieBracketBasis L ε P := by
  let π : complex_coordinate_condition n (𝓞 F) →ₗ[ℤ] complex_coordinate_condition n F := (ε.mulVecLin.toAddMonoidHom.comp ((extend_integer_vector F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v wed_100 using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ exists_homogeneous_polynomial_over_algebra F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, exists_homogeneous_polynomial_over_algebra, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (wed_100 k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace IntegralLieBracketBasis
variable (h : IntegralLieBracketBasis L ε P)
include h
theorem exists_base_coordinates_of_galois_stable_line : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem eq_of_projected_substitution_eq {x y : complex_coordinate_condition m ℚ} (e : P *ᵥ exists_homogeneous_polynomial_over_algebra F x = P *ᵥ exists_homogeneous_polynomial_over_algebra F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [homogeneous_substitution_sub, mulVec_sub, e, sub_self]))
theorem vec_mul_injective_mul_representation {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * minpoly_eq_of_monic_irreducible F A = P * minpoly_eq_of_monic_irreducible F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.eq_of_projected_substitution_eq (by rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, mulVec_mulVec, e])
theorem exists_projected_preimage (w : complex_coordinate_condition n F) : ∃ x, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w := by
  classical
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.exists_theta_mem_mul_with_smul_identity fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x, ?_⟩
  rw [base_change_rat_smul, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 is_compatible_lie_extension)]
theorem exists_rational_functional_and_solution (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * minpoly_eq_of_monic_irreducible F B = ε * A := by
  choose x hx using fun j => h.exists_projected_preimage fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem integer_matrix_extension_factor (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * minpoly_eq_of_monic_irreducible F (pairing_condition_of_abs_det_le B) = ε * A.map (extend_integer_vector F) := by
  choose x hx using fun j => h.exists_theta_mem_mul_with_smul_identity fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem ad_projected_mul_eq (v : complex_coordinate_condition n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [ad_rat_cast h.cf, chain_matrix_conditions_iff_descends.1 h.cf, Matrix.mul_assoc, h.exists_base_coordinates_of_galois_stable_line]
theorem exists_simple_lie_retract : ∃ L' : IntegralLieBracket m, rectangular_matrix_condition L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.integer_matrix_extension_factor (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (extend_integer_vector F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (minpoly_eq_map_int _).symm).trans (hc i)).trans ?_
    rw [q, h.ad_projected_mul_eq, Matrix.map_mul, map_matrix_ad, ← Matrix.mul_assoc, chain_matrix_conditions_iff_descends.1 h.cf, Matrix.mul_assoc, ← e]
  have cont_diff_at_smul_fderiv_apply : ∀ x : complex_coordinate_condition m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [ad_eq_structure_matrix, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ exists_homogeneous_polynomial_over_algebra F (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← minpoly_eq_map_int (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.vec_mul_injective_mul_representation ?_)⟩, cont_diff_at_smul_fderiv_apply⟩
  · have : (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun a => c i a j) = (-1 : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun a => c j a i := h.eq_of_projected_substitution_eq (by
      rw [base_change_rat_smul, mulVec_smul, hw, hw, ad_mul_vec_eq_neg_swap, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, exists_homogeneous_polynomial_over_algebra F (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, exists_homogeneous_polynomial_over_algebra, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [minpoly_eq_map_int, minpoly_eq_map_int, s, t, cont_diff_at_smul_fderiv_apply, hw, ad_mul_vec_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem trdeg_of_independent_coordinate_polynomials {A : transform_compatible n F} {B : transform_compatible m ℚ} (e : P * minpoly_eq_of_monic_irreducible F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : complex_coordinate_condition m ℚ →ₗ[ℚ] complex_coordinate_condition n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ exists_homogeneous_polynomial_over_algebra F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ exists_homogeneous_polynomial_over_algebra F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.exists_base_coordinates_of_galois_stable_line, rat_matrix_mul_vec_scalar_extension, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← trace_restrict_scalars_mul_vec]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.exists_projected_preimage w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : rectangular_matrix_condition L' L P)
include l
theorem derivation_bound_of_galois (u v : complex_coordinate_condition m ℚ) : u ⬝ᵥ scaled_mul_mem_filtration L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ exists_homogeneous_polynomial_over_algebra F u) ⬝ᵥ scaled_mul_mem_filtration L F *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F v) := by
  rw [dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2]
  refine h.trdeg_of_independent_coordinate_polynomials ?_ ?_
  · rw [map_rational_matrix_mul_1, ← ad_base_change_1, ← ad_base_change_1, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← chain_matrix_conditions_iff_descends.1 h.cf, ← ad_rat_cast h.cf, mulVec_mulVec _ ε, h.exists_base_coordinates_of_galois_stable_line]
theorem exists_dual_coordinate_expansion {u : complex_coordinate_condition m ℚ} {i : Fin n} {t : F} (e : P *ᵥ exists_homogeneous_polynomial_over_algebra F u = ε *ᵥ Pi.single i t) (x : complex_coordinate_condition m ℚ) :
    u ⬝ᵥ scaled_mul_mem_filtration L' ℚ *ᵥ x = Algebra.trace ℚ F ((scaled_mul_mem_filtration L F *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x) i * t) := by
  rw [h.derivation_bound_of_galois l, e, mul_vec_pairing_self_adjoint h.cf, mulVec_mulVec _ ε, h.exists_base_coordinates_of_galois_stable_line, single_dotProduct, mul_comm]
theorem det {J : complex_coordinate_condition n ℝ} (p : J ∈ homogeneous_system_of_integral_extension L) : (scaled_mul_mem_filtration L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.exists_projected_preimage (Pi.single i ((scaled_mul_mem_filtration L F *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x) i)⁻¹)
  have := h.exists_dual_coordinate_expansion l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : complex_coordinate_condition m ℚ} {z : complex_coordinate_condition m ℤ} (e : scaled_mul_mem_filtration L' ℚ *ᵥ x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z) : ∃ x', prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x' = ((discr F * (scaled_mul_mem_filtration L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (scaled_mul_mem_filtration L F *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x) i = b := fun i => integral_finrank_mul_of_trace fun b => by
    obtain ⟨u, hu⟩ := h.exists_theta_mem_mul_with_smul_identity (Pi.single i b)
    rw [show extend_integer_vector F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.exists_dual_coordinate_expansion l hu, e]; simp [dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.exists_theta_mem_mul_with_smul_identity ((scaled_mul_mem_filtration L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.eq_of_projected_substitution_eq ?_⟩
  have s : extend_integer_vector F ∘ b = (discr F : F) • (scaled_mul_mem_filtration L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ exists_homogeneous_polynomial_over_algebra F x := funext fun i => (hb i).symm
  have t : ((scaled_mul_mem_filtration L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (extend_integer_vector F) = (scaled_mul_mem_filtration L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (extend_integer_vector F) _
  rw [q, map_matrix_mul_vec_1, s, t, mulVec_smul, ← exists_spanning_families_of_power_bound, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.exists_base_coordinates_of_galois_stable_line, base_change_rat_smul, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : complex_coordinate_condition n ℝ} (p : J ∈ homogeneous_system_of_integral_extension L) : (scaled_mul_mem_filtration L' ℤ).det.natAbs ≤ ((discr F).natAbs * (scaled_mul_mem_filtration L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (scaled_mul_mem_filtration L' ℚ)⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : scaled_mul_mem_filtration L' ℤ * of (fun a i => x i a) = (discr F * (scaled_mul_mem_filtration L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (scaled_mul_mem_filtration L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration]
    · simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (scaled_mul_mem_filtration L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℚ) p ((Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end IntegralLieBracketBasis

end finite_scale_index.E.ArithmeticCoordinates_2
