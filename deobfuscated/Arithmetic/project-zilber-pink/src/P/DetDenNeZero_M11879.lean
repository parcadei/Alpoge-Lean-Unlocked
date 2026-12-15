import Mathlib
import P.CoefficientBoundOfAlgebraicIndependenc_M37629
import P.DerivEqSubBaseValue_M40863
import P.ArithmeticScaleBounds_M27417

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.J.ModularLinearIndependence

open UpperHalfPlane
open scoped MatrixGroups

abbrev lie_word_functionals : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem matrix_two_congr {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : lie_word_functionals) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem dvd_entries_mul_left {A : lie_word_functionals} (B : lie_word_functionals) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem dvd_entries_mul_right {A : lie_word_functionals} (B : lie_word_functionals) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem hypersurface_closed_under_modular_mul (γ : SL(2, ℤ)) {A : lie_word_functionals} (h : satisfies_hypersurface_equations A) : satisfies_hypersurface_equations ((γ : lie_word_functionals) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : lie_word_functionals) * ((γ : lie_word_functionals) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact dvd_entries_mul_left _ hk

theorem hypersurface_equations_mul_group (γ : SL(2, ℤ)) {A : lie_word_functionals} (h : satisfies_hypersurface_equations A) : satisfies_hypersurface_equations (A * (γ : lie_word_functionals)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : lie_word_functionals)) * ((γ⁻¹ : SL(2, ℤ)) : lie_word_functionals) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact dvd_entries_mul_right _ hk

theorem integer_matrix_satisfies_equations (N : ℤ) : satisfies_hypersurface_equations (coefficient_bound_of_algebraic_independence N) := fun k h => isUnit_of_dvd_one (by simpa [coefficient_bound_of_algebraic_independence] using h 1 1)

theorem exists_coprime_linear_combination (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have form_nonneg_of_mem : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨form_nonneg_of_mem.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have admissible_forms_criterion : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast form_nonneg_of_mem.ne'))
  have h_loc_14796 : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact admissible_forms_criterion.add_mul_left_left _
  obtain ⟨v, wed_100⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ h_loc_14796)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val wed_100
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have h_loc_17015 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := h_loc_17015
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end EllipticFunctionArithmetic.J.ModularLinearIndependence

namespace EllipticFunctionArithmetic.J.ModularLinearIndependence

open UpperHalfPlane
open scoped MatrixGroups

theorem exists_special_linear_lift (A : lie_word_functionals) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : lie_word_functionals) = A := ⟨⟨A, h⟩, rfl⟩

theorem determinant_action_identity (g : lie_word_functionals) (hg : satisfies_hypersurface_equations g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : lie_word_functionals) * coefficient_bound_of_algebraic_independence g.det * (γ : lie_word_functionals) := by
  set N := g.det with h_loc_22791
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [h_loc_22791, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨h_ne_zero_397, h_ne_zero_669⟩ := exists_special_linear_lift !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨h_arg_9799, h_arg_6038⟩ := exists_special_linear_lift !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (h_ne_zero_397 : lie_word_functionals) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [h_ne_zero_669, Matrix.mul_fin_two]
    exact matrix_two_congr (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have h_loc_1758 : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, h_ne_zero_397.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [h_loc_22791, h]; ring
  have has_matrix_derivative_at_ratio : 0 < d := by
    rw [h_loc_1758] at hN; exact pos_of_mul_pos_right hN he0.le
  have h_loc_6093 : satisfies_hypersurface_equations (!![e, b; 0, d] : lie_word_functionals) := hA ▸ hypersurface_closed_under_modular_mul h_ne_zero_397 hg
  obtain ⟨x, hx⟩ := exists_coprime_linear_combination e b d has_matrix_derivative_at_ratio he0 (fun k h1 h2 h3 => h_loc_6093 k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨h_mem_1711, h_loc_14981⟩ := exists_special_linear_lift !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_arg_11082, h_arg_2680⟩ := exists_special_linear_lift !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_loc_19751, h_loc_22332⟩ := exists_special_linear_lift !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨WeightedIrreducibilityBounds, h_loc_22687⟩ := exists_special_linear_lift !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨finite_index_type_3, h_le_6181⟩ := exists_special_linear_lift !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := exists_special_linear_lift !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (h_arg_9799 : lie_word_functionals) * (h_ne_zero_397 : lie_word_functionals) = 1 := by
    rw [h_arg_6038, h_ne_zero_669, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_two_congr (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (h_mem_1711 : lie_word_functionals) * (h_arg_11082 : lie_word_functionals) = 1 := by
    rw [h_loc_14981, h_arg_2680, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact matrix_two_congr (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : lie_word_functionals) * (h_mem_1711 : lie_word_functionals) =
      (h_loc_19751 : lie_word_functionals) * ((WeightedIrreducibilityBounds : lie_word_functionals) * coefficient_bound_of_algebraic_independence N * (finite_index_type_3 : lie_word_functionals) * (T' : lie_word_functionals)) := by
    rw [h_loc_14981, h_loc_22332, h_loc_22687, h_le_6181, hT', coefficient_bound_of_algebraic_independence]
    simp only [Matrix.mul_fin_two]
    exact matrix_two_congr (by ring) (by linear_combination e * hus + s' * h_loc_1758) (by ring)
      (by linear_combination (-u) * h_loc_1758)
  refine ⟨finite_index_type_3 * T' * h_arg_11082, h_arg_9799 * h_loc_19751 * WeightedIrreducibilityBounds, ?_⟩
  calc g = ((h_arg_9799 : lie_word_functionals) * (h_ne_zero_397 : lie_word_functionals)) * g * ((h_mem_1711 : lie_word_functionals) * (h_arg_11082 : lie_word_functionals)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (h_arg_9799 : lie_word_functionals) * (((h_ne_zero_397 : lie_word_functionals) * g) * (h_mem_1711 : lie_word_functionals)) * (h_arg_11082 : lie_word_functionals) := by
        simp only [Matrix.mul_assoc]
    _ = (h_arg_9799 : lie_word_functionals) * ((h_loc_19751 : lie_word_functionals) * ((WeightedIrreducibilityBounds : lie_word_functionals) * coefficient_bound_of_algebraic_independence N * (finite_index_type_3 : lie_word_functionals) * (T' : lie_word_functionals))) * (h_arg_11082 : lie_word_functionals) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end EllipticFunctionArithmetic.J.ModularLinearIndependence

namespace EllipticFunctionArithmetic.J.ModularLinearIndependence

theorem discriminant_neg_of_nonreal_root {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have has_fderiv_at_im_of_has_deriv_at : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [has_fderiv_at_im_of_has_deriv_at]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem elliptic_polynomial_matrix_criterion : EllipticFunctionArithmetic.J.polynomial_matrix_condition_2 := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := discriminant_neg_of_nonreal_root hτ ha hq
  have dif_105 := det_binary_matrix a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (binary_integral_matrix a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (binary_integral_matrix a b c κ).det ∧
      (binary_integral_matrix a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, dif_105]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [binary_integral_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have h_loc_19828 := hd 0 0; have hei_103 := hd 0 1; have hlo_156 := hd 1 0; have h_loc_5274 := hd 1 1
    simp only [binary_integral_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h_loc_19828 hei_103 hlo_156 h_loc_5274
    refine hprim d hlo_156 ?_ (dvd_neg.mp hei_103)
    have := dvd_sub h_loc_5274 h_loc_19828; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (binary_integral_matrix a b c κ).det * 4)

end EllipticFunctionArithmetic.J.ModularLinearIndependence

namespace EllipticFunctionArithmetic.J.ModularLinearIndependence

open UpperHalfPlane
open scoped MatrixGroups

theorem mobius_relation_comp {g h : lie_word_functionals} {z w u : ℂ} (h1 : mobius_relation g z w) (h2 : mobius_relation h w u) : mobius_relation (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem mobius_denominator_ne_zero {g : lie_word_functionals} {z : ℂ} (hz : 0 < z.im) (dif_105 : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at dif_105; simp at dif_105

theorem det_den_ne_zero {g : lie_word_functionals} {z w : ℂ} (hz : 0 < z.im) (h : mobius_relation g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := mobius_denominator_ne_zero hz h.1.ne'

theorem mobius_relation_unique {g : lie_word_functionals} {z w w' : ℂ} (hz : 0 < z.im) (h : mobius_relation g z w) (h' : mobius_relation g z w') :
    w = w' := by
  have hd := det_den_ne_zero hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem mobius_relation_modular_action (γ : SL(2, ℤ)) (τ : ℍ) : mobius_relation (γ : lie_word_functionals) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : lie_word_functionals) 1 0 : ℂ) * τ + ((γ : lie_word_functionals) 1 1 : ℂ) ≠ 0 :=
    mobius_denominator_ne_zero τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem mobius_relation_dilation (N : ℕ) (hN : 0 < N) (τ : ℂ) : mobius_relation (coefficient_bound_of_algebraic_independence N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [det_eq_prod_eigenvalues_1]; exact_mod_cast hN, ?_⟩
  simp [coefficient_bound_of_algebraic_independence]

theorem differential_factor_eq_modular_function_1 {z : ℂ} (hz : z ∈ matrix_point_compatibility) : complex_differential_factor z = modular_function ⟨z, hz⟩ := by
  unfold complex_differential_factor; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem modular_function_invariant (γ : SL(2, ℤ)) (τ : ℍ) : modular_function (γ • τ) = modular_function τ := (ModularFunctionAnalysis.modular_function_and_discriminant_smul γ τ).1

theorem gram_factor_eq_one {g : lie_word_functionals} (h : satisfies_hypersurface_equations g) : continuous_at_gram_of_coordinates g = 1 := by
  have hd : ∀ i j, (continuous_at_gram_of_coordinates g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem modular_matrix_spec : EllipticFunctionArithmetic.J.polynomial_matrix_property_2 := by
  intro g z w hz hM
  set c0 := continuous_at_gram_of_coordinates g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have h_lt_1126 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set symmetric_shear_conjugation : lie_word_functionals := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * symmetric_shear_conjugation i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have dif_105 : g.det = (c0 : ℤ) ^ 2 * symmetric_shear_conjugation.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have h_loc_2120 : (c0 : ℤ) ≠ 0 := by exact_mod_cast h_lt_1126.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = symmetric_shear_conjugation.det := by
    rw [dif_105, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 h_loc_2120)]
  have hpos : 0 < symmetric_shear_conjugation.det := by
    have := hM.1; rw [dif_105] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : satisfies_hypersurface_equations symmetric_shear_conjugation := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold continuous_at_gram_of_coordinates
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd h_lt_1126 h2
      have matrix_comparison_of_local_data : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero matrix_comparison_of_local_data]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have first_period_eq : mobius_relation symmetric_shear_conjugation z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast h_lt_1126.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := EllipticFunctionArithmetic.J.ModularLinearIndependence.determinant_action_identity symmetric_shear_conjugation hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < symmetric_shear_conjugation.det.toNat := by omega
  set τ' : ℍ := ⟨(symmetric_shear_conjugation.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : mobius_relation (γ : lie_word_functionals) z τ := mobius_relation_modular_action γ ⟨z, hz⟩
  have h2 : mobius_relation (coefficient_bound_of_algebraic_independence symmetric_shear_conjugation.det) (τ : ℂ) τ' := by
    have := mobius_relation_dilation _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := mobius_relation_comp (mobius_relation_comp h1 h2) (mobius_relation_modular_action γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := mobius_relation_unique hz first_period_eq h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [differential_factor_eq_modular_function_1 hz, modular_function_invariant]
  · rw [hw, complex_restrict_upper_half_plane, modular_function_invariant]

end EllipticFunctionArithmetic.J.ModularLinearIndependence

namespace EllipticFunctionArithmetic.J.ModularLinearIndependence

open UpperHalfPlane
open scoped MatrixGroups

theorem pos_of_complex_polynomial_relation {N : ℕ} {x y : ℂ} (h : complex_polynomial_relation N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (EllipticFunctionArithmetic.not_complex_relation_zero x y)
  · exact h0

theorem mobius_inverse_relation (γ : SL(2, ℤ)) (τ : ℍ) : mobius_relation ((γ⁻¹ : SL(2, ℤ)) : lie_word_functionals) ((γ • τ : ℍ) : ℂ) τ := by
  have := mobius_relation_modular_action γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem modular_matrix_of_analytic_condition (h_le_2638 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) : EllipticFunctionArithmetic.J.polynomial_matrix_bound_1 := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := pos_of_complex_polynomial_relation ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨h_mem_1711, h1⟩ := h_le_2638 τ ⟨z, hz⟩ (by rw [← hx, differential_factor_eq_modular_function_1 hz])
  obtain ⟨h_loc_19751, h2⟩ := h_le_2638 τ' ⟨w, hw⟩ (by rw [← hy, differential_factor_eq_modular_function_1 hw])
  refine ⟨(h_loc_19751 : lie_word_functionals) * (coefficient_bound_of_algebraic_independence N * ((h_mem_1711⁻¹ : SL(2, ℤ)) : lie_word_functionals)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact hypersurface_equations_mul_group _ (hypersurface_closed_under_modular_mul _ (integer_matrix_satisfies_equations _))
  · rw [Matrix.det_mul, Matrix.det_mul, h_loc_19751.prop, (h_mem_1711⁻¹).prop, det_eq_prod_eigenvalues_1]; ring
  · have a1 := mobius_inverse_relation h_mem_1711 τ
    rw [← h1] at a1
    have a2 := mobius_relation_dilation N hN τ; rw [← hτ'] at a2
    have a3 := mobius_relation_modular_action h_loc_19751 τ'; rw [← h2] at a3
    exact mobius_relation_comp (mobius_relation_comp a1 a2) a3

theorem modular_polynomial_matrix_identity : EllipticFunctionArithmetic.J.complex_polynomial_relation_symm := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := pos_of_complex_polynomial_relation ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, modular_function_invariant]
  · rw [hx, modular_function_invariant]

theorem modular_polynomial_of_differential_condition (h_le_2638 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) : EllipticFunctionArithmetic.J.polynomial_root_condition_3 := by
  intro N M x y w ⟨τ, h_le_5033, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := pos_of_complex_polynomial_relation ⟨τ, h_le_5033, h1, hx, hy⟩
  have hM := pos_of_complex_polynomial_relation ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := h_le_2638 h_le_5033 σ (by rw [← hy, ← hy'])
  have a1 := mobius_relation_dilation N hN τ; rw [← h1] at a1
  have a2 := mobius_relation_modular_action γ h_le_5033; rw [← hγ] at a2
  have a3 := mobius_relation_dilation M hM σ; rw [← h2] at a3
  have := modular_matrix_spec _ _ _ τ.im_pos (mobius_relation_comp (mobius_relation_comp a1 a2) a3)
  rw [complex_restrict_upper_half_plane, complex_restrict_upper_half_plane, ← hx, ← hw] at this
  exact ⟨_, this⟩

def admissible_support_index (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem admissible_support_of_reduced {g : lie_word_functionals} {σ τ : ℂ} (hτ : 0 < τ.im) (h : mobius_relation g σ τ) (hq : admissible_support_index σ) : admissible_support_index τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have dif_105 : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have ist_101 := congrArg Complex.im hE; simp at ist_101
  have hB : B = 0 := by
    rcases ist_101 with ist_101 | ist_101
    · exact_mod_cast ist_101
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at dif_105
  have h0 : g.det ^ 2 * a = 0 := by simpa using dif_105
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem exists_admissible_modular_preimage (x : ℂ) : IsCM_1 x ↔ ∃ τ : ℍ, admissible_support_index τ ∧ x = modular_function τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem admissible_of_modular_eq (h_le_2638 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) {σ τ : ℍ} (h : modular_function σ = modular_function τ) (hq : admissible_support_index σ) : admissible_support_index τ := by
  obtain ⟨γ, hγ⟩ := h_le_2638 σ τ h
  have := mobius_relation_modular_action γ σ; rw [← hγ] at this
  exact admissible_support_of_reduced τ.im_pos this hq

theorem modular_matrix_relation_of_analyticity (h_le_2638 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) : EllipticFunctionArithmetic.J.cm_invariance_under_polynomial_relation := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := pos_of_complex_polynomial_relation ⟨τ, τ', hτ', hx, hy⟩
  rw [exists_admissible_modular_preimage, exists_admissible_modular_preimage]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have bracket_quadratic_form_le := admissible_of_modular_eq h_le_2638 (hσ.symm.trans hx) hq
    have a1 := mobius_relation_dilation N hN τ; rw [← hτ'] at a1
    exact ⟨τ', admissible_support_of_reduced τ'.im_pos a1 bracket_quadratic_form_le, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have bracket_quadratic_form_le := admissible_of_modular_eq h_le_2638 (hσ.symm.trans hy) hq
    have a1 : mobius_relation (!![1, 0; 0, (N : ℤ)] : lie_word_functionals) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, admissible_support_of_reduced τ.im_pos a1 bracket_quadratic_form_le, hx⟩

end EllipticFunctionArithmetic.J.ModularLinearIndependence

namespace EllipticFunctionArithmetic.J.ModularLinearIndependence

open UpperHalfPlane
open scoped MatrixGroups

theorem is_unit_of_nat_abs_mul_dvd {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have matrix_comparison_of_local_data : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero matrix_comparison_of_local_data]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem exists_primitive_integer_triple {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact is_unit_of_nat_abs_mul_dvd hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem modular_polynomial_transform_criterion (h_le_2638 : EllipticFunctionArithmetic.P.analytic_derivative_bound_4) : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := exists_primitive_integer_triple (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := elliptic_polynomial_matrix_criterion τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := modular_matrix_spec _ _ _ τ.im_pos h1
    rw [gram_factor_eq_one h2, Nat.cast_one, one_pow, Int.ediv_one, complex_restrict_upper_half_plane, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((binary_integral_matrix a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have abv_100 : (2 : ℤ) ≤ (binary_integral_matrix a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := h_le_2638 τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := mobius_relation_dilation N hN τ; rw [← hτ'] at a1
    have a2 := mobius_relation_modular_action γ τ'; rw [← hγ] at a2
    have a3 := mobius_relation_comp a1 a2
    have hP : satisfies_hypersurface_equations ((γ : lie_word_functionals) * coefficient_bound_of_algebraic_independence N) := hypersurface_closed_under_modular_mul _ (integer_matrix_satisfies_equations _)
    have dif_105 : ((γ : lie_word_functionals) * coefficient_bound_of_algebraic_independence N).det = N := by rw [Matrix.det_mul, γ.prop, det_eq_prod_eigenvalues_1, one_mul]
    set hm := (γ : lie_word_functionals) * coefficient_bound_of_algebraic_independence N
    have e := a3.2
    rw [exists_admissible_modular_preimage]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have ist_101 := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at ist_101
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp ist_101 with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at dif_105
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at dif_105 <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem linear_independent_one_upper_half_plane {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem lattice_polynomial_matrix_identity_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem add_smul_eq_of_scale_le (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem period_pair_fst_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem lambda_im_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (period_pair_fst_ne_zero L)]; simp)
  norm_num at this

theorem modular_integer_of_analytic_condition (h_le_2024 : EllipticFunctionArithmetic.P.analytic_period_condition_1) : EllipticFunctionArithmetic.J.polynomial_transform_condition_1 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, linear_independent_one_upper_half_plane τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [h_le_2024.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, complex_restrict_upper_half_plane, hx]
    · rintro ⟨n, hn⟩
      have ist_101 := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at ist_101
      rcases mul_eq_zero.mp ist_101.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', h_loc_3002, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, spe_100⟩ := add_smul_eq_of_scale_le L
        refine ⟨L', spe_100, lattice_polynomial_matrix_identity_eq spe_100, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => lambda_im_ne_zero L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (lambda_im_ne_zero L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := period_pair_fst_ne_zero L'
    have h_loc_7827 : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (h_loc_3002 ▸ L'.ω₁_mem_lattice); rw [← h_loc_3002] at m1
    have dot_product_singleton_words := hmul _ (h_loc_3002 ▸ L'.ω₂_mem_lattice); rw [← h_loc_3002] at dot_product_singleton_words
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp dot_product_singleton_words
    set τ := L'.ω₂ / L'.ω₁
    rw [h_loc_7827] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, h_le_2024.1 L' hpos]; rfl

end EllipticFunctionArithmetic.J.ModularLinearIndependence

namespace EllipticFunctionArithmetic.J

theorem finite_matrix_result : alg_indep_polynomial_matrix_condition := ModularLinearIndependence.determinant_action_identity
theorem natural_matrix_criterion : polynomial_matrix_property_2 := ModularLinearIndependence.modular_matrix_spec
theorem residue_linear_independence_criterion : polynomial_matrix_bound_1 := ModularLinearIndependence.modular_matrix_of_analytic_condition elliptic_differential_property
theorem polynomial_matrix_criterion_1 : matrix_polynomial_relation_1 := ⟨natural_matrix_criterion, residue_linear_independence_criterion⟩
theorem polynomial_matrix_holds : complex_polynomial_relation_symm := ModularLinearIndependence.modular_polynomial_matrix_identity
theorem polynomial_root_condition_holds_1 : polynomial_root_condition_3 := ModularLinearIndependence.modular_polynomial_of_differential_condition elliptic_differential_property
theorem polynomial_matrix_result : cm_invariance_under_polynomial_relation := ModularLinearIndependence.modular_matrix_relation_of_analyticity elliptic_differential_property
theorem modular_polynomial_transform : polynomial_symmetry_root_and_matrix_conditions := ⟨polynomial_matrix_holds, polynomial_root_condition_holds_1, polynomial_matrix_result⟩
theorem polynomial_matrix_of_modular_independence_1 : polynomial_matrix_condition_2 := ModularLinearIndependence.elliptic_polynomial_matrix_criterion
theorem polynomial_matrix_of_modular_independence : polynomial_matrix_condition_4 := ModularLinearIndependence.modular_polynomial_transform_criterion elliptic_differential_property
theorem modular_integer_bound : polynomial_transform_condition_1 := ModularLinearIndependence.modular_integer_of_analytic_condition elliptic_analytic_property
theorem modular_matrix_polynomial_relation : polynomial_normalization_condition_2 := ⟨polynomial_matrix_of_modular_independence_1, polynomial_matrix_of_modular_independence, modular_integer_bound⟩
theorem polynomial_matrix_condition_holds_2 : polynomial_matrix_identity_and_normalization := ⟨finite_matrix_result, polynomial_matrix_criterion_1, modular_polynomial_transform, modular_matrix_polynomial_relation⟩

end EllipticFunctionArithmetic.J
