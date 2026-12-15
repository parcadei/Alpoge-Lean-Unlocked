module
public import P.KroneckerReductionHypotheses_M40439
public import P.ModularTorsionCoordinatesNe_M90333
import P.KroneckerLocalFactorEstimate_M76744
import P.DedekindFieldConditionHolds_M22354

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma reduction_mul_vec_comp {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma exists_local_factor_matrix_of_det (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ PrescribedLocalFactors A (upper_half_plane_point c) (upper_half_plane_point c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [upper_half_plane_point, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [upper_half_plane_point, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma is_integral_of_mem_prime_complex_subring {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ prime_complex_subring p) : IsIntegral ℤ y := by
  have hle : prime_complex_subring p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold prime_complex_subring
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have ten_101 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [ten_101]
  exact hle hy

private lemma valuation_divisor_eq_one {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem kronecker_reduction_at_good_prime (hT : KroneckerReductionHypotheses) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (h_loc_23822 : ∀ v, v ≠ 0 → ιM (Ξ v) = valuation_exponent_1 (ternary_index c) p *
      modular_torsion_coordinate (ternary_index c) p v (g • upper_half_plane_point c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • upper_half_plane_point c) = g • upper_half_plane_point c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := ternary_index c with hk
  set τ := upper_half_plane_point c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← reduction_mul_vec_comp, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ special_linear_representatives c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU h_subset_15
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (fixes_point_iff_representative c U).2 hU]
    apply hab _ hfix
    rw [h_subset_15]
    simp only [← reduction_mul_vec_comp, inv_mul_cancel_right]
  obtain ⟨eva_108, m, hm⟩ :=
    modular_torsion_coordinates_ne dedekind_field_condition_holds ha' hb' hab'
  have h_loc_23056 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      valuation_exponent_1 k p * modular_torsion_coordinate k p a' τ := by
    rw [h_loc_23822 _ ha, hT.prime_residue_condition_116]
  have h_loc_23570 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      valuation_exponent_1 k p * modular_torsion_coordinate k p b' τ := by
    rw [h_loc_23822 _ hb, hT.prime_residue_condition_116]
  obtain ⟨l, A, hl, hA, h_loc_20386⟩ := exists_local_factor_matrix_of_det c
  have h_le_6219 : IsIntegral ℤ (modular_discriminant (g • τ)) := by
    rw [(hT.fiber_card_prod_le_card_fin.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact discriminant_integral_of_self_factors hT hl hA h_loc_20386
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v wed_100
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, h_loc_23822 v wed_100]
      exact scaled_torsion_coordinate_integral hT k p h_le_6219 wed_100
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have h_loc_11939 : w'.valuation M ((6 * p : ℕ) : M) = 1 := valuation_divisor_eq_one hw' dvd_rfl
  have h_loc_25155 : w'.valuation M (valuation_exponent_1 k p : M) = 1 := by
    rw [valuation_exponent_1, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, valuation_divisor_eq_one hw' (Dvd.dvd.mul_right (by norm_num) p), h_loc_11939,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((valuation_exponent_1 k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have h_ne_zero_699 : modular_torsion_coordinate k p b' τ - modular_torsion_coordinate k p a' τ ≠ 0 := sub_ne_zero.2 eva_108
  have h_loc_18889 : ιM d = valuation_exponent_1 k p * (modular_torsion_coordinate k p b' τ - modular_torsion_coordinate k p a' τ) := by
    rw [hd, map_sub, h_loc_23056, h_loc_23570]
    ring
  have has_matrix_derivative_at_ratio : d ≠ 0 := fun h => by
    have h' := h_loc_18889
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 h_ne_zero_699 h'.symm
  set y : M := (valuation_exponent_1 k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have h_loc_24412 : ιM y = (6 * p : ℂ) ^ m / (modular_torsion_coordinate k p b' τ - modular_torsion_coordinate k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, h_loc_18889]
    push_cast
    field_simp
  have h_loc_2761 : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (prime_complex_subring p) := ⟨fun z =>
      (isIntegral_algHom_iff (prime_complex_subring p).subtype.toIntAlgHom Subtype.val_injective).1
        (is_integral_of_mem_prime_complex_subring z.2)⟩
    rw [h_loc_24412]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 h_loc_2761⟩ : 𝓞 M)
  have hdy : d * y = (valuation_exponent_1 k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ has_matrix_derivative_at_ratio]
  have has_independent_restrictions : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, h_loc_25155, h_loc_11939, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle has_independent_restrictions

end Corollaries_1
