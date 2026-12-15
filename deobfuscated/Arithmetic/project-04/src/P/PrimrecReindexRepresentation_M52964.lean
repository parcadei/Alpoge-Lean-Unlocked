import Mathlib
import P.DifferentialGeneratingSystem_M24674
import P.LogProductRatioLeMatrixBound_M49818
import P.CoeffCompScalarMulVariable_M38568

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.PolynomialCoordinates_5

open Polynomial residue_matrix_condition_6.E

abbrev valuation_tuple_equivalent (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev indexed_extension_type (z : ℕ) : Type := {i : valuation_tuple_equivalent z // i.1.val + 1 < z}

noncomputable def primrec_reindex_representation {CyclotomicBaseField : Type} [Field CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField) :
    MvPolynomial (valuation_tuple_equivalent z) ℤ →ₐ[ℤ] CyclotomicBaseField :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def integral_matrix_candidates (z : ℕ) : Subring (MvPolynomial (valuation_tuple_equivalent z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : indexed_extension_type z → valuation_tuple_equivalent z)).range.toSubring

theorem aeval_mem_of_coefficients {R CyclotomicBaseField ι' S : Type} [CommRing R] [Field CyclotomicBaseField] [Algebra R CyclotomicBaseField] [SetLike S CyclotomicBaseField]
    [SubringClass S CyclotomicBaseField] (T : S)
    (x : ι' → CyclotomicBaseField) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R CyclotomicBaseField r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem reindex_representation_injective {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (hAI : AlgebraicIndependent ℚ (fun i : valuation_tuple_equivalent z => η i.1)) : Function.Injective (primrec_reindex_representation z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (valuation_tuple_equivalent z) ℤ,
      primrec_reindex_representation z η p = MvPolynomial.aeval (fun i : valuation_tuple_equivalent z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem mem_cyclotomic_coordinate_field {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ cyclotomic_coordinate_field_2 z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem representation_mem_simple_adjoin {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (valuation_tuple_equivalent z) ℤ) :
    primrec_reindex_representation z η x ∈ Algebra.adjoin (cyclotomic_coordinate_field_2 z η) {η w} := by
  refine aeval_mem_of_coefficients (R := ℤ) (Algebra.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, mem_cyclotomic_coordinate_field z η i.1 hi⟩ : cyclotomic_coordinate_field_2 z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem representation_mem_coordinate_field {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (d : MvPolynomial (valuation_tuple_equivalent z) ℤ) (hd : d ∈ integral_matrix_candidates z) : primrec_reindex_representation z η d ∈ cyclotomic_coordinate_field_2 z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : indexed_extension_type z → valuation_tuple_equivalent z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [primrec_reindex_representation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : indexed_extension_type z, ((fun i : valuation_tuple_equivalent z => η i.1) ∘ Subtype.val) i ∈ cyclotomic_coordinate_field_2 z η :=
    fun i => mem_cyclotomic_coordinate_field z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ CyclotomicBaseField r ∈ cyclotomic_coordinate_field_2 z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact aeval_mem_of_coefficients (R := ℤ) (S := IntermediateField ℚ CyclotomicBaseField) (cyclotomic_coordinate_field_2 z η) _ h1 d' h2

def cyclotomic_coordinate_set {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField) : Set CyclotomicBaseField :=
  {k | ∃ d ∈ integral_matrix_candidates z, ∃ x ∈ integral_matrix_candidates z, primrec_reindex_representation z η d ≠ 0 ∧ primrec_reindex_representation z η x = primrec_reindex_representation z η d * k}

noncomputable def cyclotomic_coordinate_field_1 {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField) :
    IntermediateField ℚ CyclotomicBaseField where
  carrier := cyclotomic_coordinate_set z η
  mul_mem' := by
    rintro a b ⟨d1, exists_normalized_moment_derivative, x1, hx1, h_le_860, h1⟩ ⟨d2, has_deriv_at_linear_mul_difference, deformed_anticommutator, hx2, h_loc_8823, h2⟩
    refine ⟨d1 * d2, (integral_matrix_candidates z).mul_mem exists_normalized_moment_derivative has_deriv_at_linear_mul_difference, x1 * deformed_anticommutator, (integral_matrix_candidates z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_le_860 h_loc_8823
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (integral_matrix_candidates z).one_mem, 1, (integral_matrix_candidates z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, exists_normalized_moment_derivative, x1, hx1, h_le_860, h1⟩ ⟨d2, has_deriv_at_linear_mul_difference, deformed_anticommutator, hx2, h_loc_8823, h2⟩
    refine ⟨d1 * d2, (integral_matrix_candidates z).mul_mem exists_normalized_moment_derivative has_deriv_at_linear_mul_difference, x1 * d2 + deformed_anticommutator * d1,
      (integral_matrix_candidates z).add_mem ((integral_matrix_candidates z).mul_mem hx1 has_deriv_at_linear_mul_difference) ((integral_matrix_candidates z).mul_mem hx2 exists_normalized_moment_derivative), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_le_860 h_loc_8823
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (integral_matrix_candidates z).one_mem, 0, (integral_matrix_candidates z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (valuation_tuple_equivalent z) ℤ), natCast_mem (integral_matrix_candidates z) _,
      (r.num : MvPolynomial (valuation_tuple_equivalent z) ℤ), intCast_mem (integral_matrix_candidates z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : CyclotomicBaseField) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, has_matrix_derivative_at_ratio, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (integral_matrix_candidates z).one_mem, 0, (integral_matrix_candidates z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero has_matrix_derivative_at_ratio hk
      · rw [h]; field_simp

theorem exists_nonzero_representation_factor {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (k : CyclotomicBaseField) (hk : k ∈ cyclotomic_coordinate_field_2 z η) :
    ∃ d ∈ integral_matrix_candidates z, ∃ x ∈ integral_matrix_candidates z, primrec_reindex_representation z η d ≠ 0 ∧ primrec_reindex_representation z η x = primrec_reindex_representation z η d * k := by
  have hle : cyclotomic_coordinate_field_2 z η ≤ cyclotomic_coordinate_field_1 z η := by
    rw [cyclotomic_coordinate_field_2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (integral_matrix_candidates z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : indexed_extension_type z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [primrec_reindex_representation]
  exact hle hk

theorem finite_dimensional_coordinate_extension {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (cyclotomic_coordinate_field z η) CyclotomicBaseField) :
    FiniteDimensional (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField := by
  set E := IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}
  have hle : cyclotomic_coordinate_field z η ≤ E.restrictScalars ℚ := by
    rw [cyclotomic_coordinate_field, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, mem_cyclotomic_coordinate_field z η i hi'⟩ : cyclotomic_coordinate_field_2 z η)
    · have : i = w := Fin.ext (by simp [exceptional_indices] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (cyclotomic_coordinate_field z η) (E.restrictScalars ℚ) CyclotomicBaseField := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) CyclotomicBaseField :=
    Module.Finite.of_restrictScalars_finite (cyclotomic_coordinate_field z η) _ CyclotomicBaseField
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem cyclotomic_coordinate_extension_bound {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : valuation_tuple_equivalent z => η i.1))
    (hfin : FiniteDimensional (cyclotomic_coordinate_field z η) CyclotomicBaseField)
    (P : (MvPolynomial (valuation_tuple_equivalent z) ℤ)[X]) (hP : Irreducible P) (exists_weighted_homogeneous_monic_relation : 1 ≤ P.natDegree) (φ : CyclotomicBaseField)
    (hφ : (P.map (primrec_reindex_representation z η).toRingHom).eval φ = 0) (N : MvPolynomial (valuation_tuple_equivalent z) ℤ)
    (hN : ∀ (v : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField),
      residue_matrix_condition_6.G.uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) v π → 0 < v (primrec_reindex_representation z η N) → 0 ≤ v φ) :
    local_scale_comparison_1 z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (valuation_tuple_equivalent z) ℤ →+* Algebra.adjoin (cyclotomic_coordinate_field_2 z η) {η w} :=
    (primrec_reindex_representation z η).toRingHom.codRestrict _ (representation_mem_simple_adjoin z η w hw)
  have h_loc_25025 : ∀ x, ((ι x : Algebra.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) : CyclotomicBaseField) = primrec_reindex_representation z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    reindex_representation_injective z η hAI (by rw [← h_loc_25025, ← h_loc_25025, h])
  have int_109 : ∀ d ∈ (integral_matrix_candidates z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd has_matrix_derivative_at_ratio
    have hmem := representation_mem_coordinate_field z η d hd
    let k : cyclotomic_coordinate_field_2 z η := ⟨primrec_reindex_representation z η d, hmem⟩
    have hk : k ≠ 0 := fun h => has_matrix_derivative_at_ratio (reindex_representation_injective z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (cyclotomic_coordinate_field_2 z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_loc_25025, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : primrec_reindex_representation z η d = algebraMap (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (cyclotomic_coordinate_field_2 z η) {η w},
      ∃ d ∈ (integral_matrix_candidates z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (cyclotomic_coordinate_field_2 z η), ∃ d ∈ integral_matrix_candidates z, d ≠ 0 ∧ ∃ x,
        primrec_reindex_representation z η x = primrec_reindex_representation z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, h_arg_9920, exists_normalized_moment_derivative, x1, hx1⟩ := hf
        obtain ⟨d2, h_arg_2386, has_deriv_at_linear_mul_difference, deformed_anticommutator, hx2⟩ := hg
        refine ⟨d1 * d2, (integral_matrix_candidates z).mul_mem h_arg_9920 h_arg_2386, mul_ne_zero exists_normalized_moment_derivative has_deriv_at_linear_mul_difference, x1 * d2 + deformed_anticommutator * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, has_matrix_derivative_at_ratio, h⟩ := exists_nonzero_representation_factor z η k k.2
        refine ⟨d, hd, fun h0 => has_matrix_derivative_at_ratio (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [primrec_reindex_representation, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, has_matrix_derivative_at_ratio, x, hx⟩ := key p
    refine ⟨d, hd, has_matrix_derivative_at_ratio, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, h_loc_25025, h_loc_25025, hx]
    exact congrArg _ hp
  have hK := finite_dimensional_coordinate_extension z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, h_loc_13288, has_matrix_derivative_at_ratio, hxy⟩ := simple_extension_subalgebra_condition hK _ rfl ι hι (integral_matrix_candidates z).toSubmonoid int_109
    hlift P hP exists_weighted_homogeneous_monic_relation φ hφ' N (fun v π wed_100 h_le_8635 => hN v π wed_100 h_le_8635)
  have h_mem_558 : ∀ p : MvPolynomial (valuation_tuple_equivalent z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ digit_indices z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [digit_indices, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, h_mem_558 x, h_mem_558 y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => has_matrix_derivative_at_ratio (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : indexed_extension_type z → valuation_tuple_equivalent z)).range := h_loc_13288
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [digit_indices, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end residue_matrix_condition_6.X.PolynomialCoordinates_5
