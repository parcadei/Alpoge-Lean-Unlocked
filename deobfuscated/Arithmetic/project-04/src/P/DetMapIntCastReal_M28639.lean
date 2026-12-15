module
public import P.WeierstrassPeriodData_M22421
import P.CombinedArithmeticConditions_M53852
import P.ExistsShiftedFourierExpansion_M27308
import P.ExistsExtensionPrimeComplexSubring_M43658

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem prime_parameter_is_primitive_root : IsPrimitiveRoot (prime_complex_parameter p) p := by
  have ten_101 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem automorphism_maps_root_to_nonzero_power (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (prime_complex_parameter p) = prime_complex_parameter p ^ c.val := by
  have hζ : IsPrimitiveRoot (prime_complex_parameter p) p := prime_parameter_is_primitive_root
  have hξ : IsPrimitiveRoot (σ (prime_complex_parameter p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : prime_complex_parameter p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem det_map_int_cast_real (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem map_int_cast_mul_2 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem modular_action_ne_zero (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply wed_100
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, det_map_int_cast_real, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem diagonal_mul_vec (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem den_pow_mul_ne_zero {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply wed_100
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure MarkedResidueVector (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance MarkedResidueVector.inst_finite_marked_residue_vector : Finite (MarkedResidueVector p) :=
  Finite.of_injective (fun a : MarkedResidueVector p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact MarkedResidueVector.ext h.1 h.2

private noncomputable instance MarkedResidueVector.modular_group_residue_action : MulAction SL(2, ℤ) (MarkedResidueVector p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, modular_action_ne_zero g a.ne, a.k⟩
  one_smul a := by
    refine MarkedResidueVector.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine MarkedResidueVector.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, map_int_cast_mul_2]

private noncomputable def marked_residue_value (a : MarkedResidueVector p) (τ : ℍ) : ℂ :=
  (valuation_exponent_1 a.k p : ℂ) * modular_torsion_coordinate a.k p a.v τ

private noncomputable def scale_marked_residue_equiv {c : ZMod p} (hc : c ≠ 0) : MarkedResidueVector p ≃ MarkedResidueVector p where
  toFun a := ⟨![c * a.v 0, a.v 1], den_pow_mul_ne_zero hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], den_pow_mul_ne_zero (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := MarkedResidueVector.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := MarkedResidueVector.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem exists_matrix_of_discriminant_conjugacy (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (modular_discriminant τ₁) = modular_discriminant τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), compatible_period_conjugation σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, h_le_8273, -⟩ := combined_arithmetic_conditions
  obtain ⟨-, h_loc_19450, h_loc_18205, h_loc_22745, -⟩ := prime_residue_properties
  obtain ⟨c, hc0, hc⟩ := automorphism_maps_root_to_nonzero_power (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨h_ne_zero_484, h_cont_80⟩ := exists_extension_prime_complex_subring (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ h_le_2881 using fun a : MarkedResidueVector p => h_loc_18205 a.k p a.v a.ne
  let β' : MarkedResidueVector p → ℕ → prime_complex_subring p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, fourier_expansion_condition p p (marked_residue_value a) fun n => (β' a n : ℂ) := h_le_2881
  have hinv : ∀ (g : SL(2, ℤ)) (a : MarkedResidueVector p) τ, marked_residue_value (g • a) (g • τ) = marked_residue_value a τ := by
    intro g a τ
    change (valuation_exponent_1 a.k p : ℂ) *
        modular_torsion_coordinate a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [h_loc_19450]
    rfl
  have hl : ∀ a n, h_ne_zero_484 (β' a n) = β' (scale_marked_residue_equiv hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← h_cont_80 _ (hβ a n)]
    exact h_loc_22745 a.k p a.v c σ (β a) (β (scale_marked_residue_equiv hc0 a)) a.ne hc0 hc (h_le_2881 a)
      (h_le_2881 (scale_marked_residue_equiv hc0 a)) n
  obtain ⟨g, hg⟩ := fourier_expansion_of_invariance valuation_condition_holds h_le_8273 marked_residue_value β' p hf hinv h_ne_zero_484
    (scale_marked_residue_equiv hc0) hl ⊤ (fun _ _ => trivial) s h_cont_80 τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, det_map_int_cast_real, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, modular_torsion_coordinate_zero_1, modular_torsion_coordinate_zero_1, map_zero]
  have wed_100 : gi.mulVec w ≠ 0 := modular_action_ne_zero g⁻¹ hw
  have h_loc_6259 : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← map_int_cast_mul_2, mul_inv_cancel]
    simp
  have h1 : σ ((valuation_exponent_1 k p : ℂ) *
      modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, wed_100, k⟩
  rw [map_mul, map_natCast, h_loc_6259] at h1
  have hM : (valuation_exponent_1 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, diagonal_mul_vec]
  exact mul_left_cancel₀ hM h1

end Corollaries_1.SubspaceDegree
