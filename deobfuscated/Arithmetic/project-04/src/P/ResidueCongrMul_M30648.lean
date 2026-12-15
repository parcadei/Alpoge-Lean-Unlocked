import P.Algebraic_M91589

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 drop_nonpos_of_zero_direction eval_section_at_point)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma eval_const_1 (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    eval_section_at_point ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [eval_section_at_point]

private lemma eval_section_zero (ξ : Fin n → K) (t : K) :
    eval_section_at_point ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [eval_section_at_point]

private lemma eval_section_add (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    eval_section_at_point ξ t (p + q) = eval_section_at_point ξ t p + eval_section_at_point ξ t q := by
  simp [eval_section_at_point, Polynomial.eval₂_add]

private lemma eval_section_mul (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    eval_section_at_point ξ t (p * q) = eval_section_at_point ξ t p * eval_section_at_point ξ t q := by
  simp [eval_section_at_point, Polynomial.eval₂_mul]

private lemma eval_section_mul_x (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    eval_section_at_point ξ t (p * Polynomial.X) = eval_section_at_point ξ t p * t := by
  simp [eval_section_at_point]

private lemma derivative_mul_x (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma derivation_mem_of_mem_simple_adjoin (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma section_derivation_remainder_mem (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (eval_section_at_point ξ t S) - eval_section_at_point ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [eval_const_1, eval_section_zero] using hξ a
  | add p q hp hq =>
    rw [eval_section_add, map_add, Polynomial.derivative_add, eval_section_add]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, eval_section_mul_x, derivative_mul_x, eval_section_add, eval_section_mul_x,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma aeval_mem_intermediate_field (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma val_eq_hom_of_mem (φ : TorusCoordinateRealization R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [TorusCoordinateRealization.val, h]

private lemma has_value_at_add (φ : TorusCoordinateRealization R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [val_eq_hom_of_mem φ hx, val_eq_hom_of_mem φ hy, val_eq_hom_of_mem φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma residue_congr_mul (φ : TorusCoordinateRealization R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [val_eq_hom_of_mem φ hx, val_eq_hom_of_mem φ hy, val_eq_hom_of_mem φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma specialize_rat (φ : TorusCoordinateRealization R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [val_eq_hom_of_mem φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma place_val_zero (φ : TorusCoordinateRealization R) : φ.val (0 : K) = 0 := by
  simpa using specialize_rat φ 0

private lemma val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  simpa using specialize_rat φ 1

private def local_derivation_defect (D : Derivation k K K) (τ : Space_1 n → TorusCoordinateRealization R) (ζ : Space_1 n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (TorusCoordinateRealization.val s ∘ τ) ζ (drop_nonpos_of_zero_direction j) - (τ ζ).val (D s)

section square_corner_absolute_value_condition
variable (D : Derivation k K K) (τ : Space_1 n → TorusCoordinateRealization R) (ζ : Space_1 n) (j : Fin n)

private lemma local_derivation_defect_algebra_map (c : k) : local_derivation_defect D τ ζ j (algebraMap k K c) = 0 := by
  have hf : TorusCoordinateRealization.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => specialize_rat (τ z) c
  simp [local_derivation_defect, hf, place_val_zero]

private lemma interpolant_error_le : local_derivation_defect D τ ζ j 0 = 0 := by
  simpa using local_derivation_defect_algebra_map D τ ζ j 0

private lemma interpolant_derivation_defect : local_derivation_defect D τ ζ j 1 = 0 := by
  simpa using local_derivation_defect_algebra_map D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (TorusCoordinateRealization.val s ∘ τ) ζ) (h_le_487 : ∀ s ∈ R, D s ∈ R)
include hdiff h_le_487

private lemma local_derivation_defect_add {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    local_derivation_defect D τ ζ j (x + y) = local_derivation_defect D τ ζ j x + local_derivation_defect D τ ζ j y := by
  have hf : TorusCoordinateRealization.val (x + y) ∘ τ = TorusCoordinateRealization.val x ∘ τ + TorusCoordinateRealization.val y ∘ τ :=
    funext fun z => has_value_at_add (τ z) hx hy
  simp only [local_derivation_defect]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, has_value_at_add _ (h_le_487 x hx) (h_le_487 y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma logarithmic_derivative_product_error {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    local_derivation_defect D τ ζ j (x * y) = (τ ζ).val x * local_derivation_defect D τ ζ j y + (τ ζ).val y * local_derivation_defect D τ ζ j x := by
  have hf : TorusCoordinateRealization.val (x * y) ∘ τ = (TorusCoordinateRealization.val x ∘ τ) * (TorusCoordinateRealization.val y ∘ τ) :=
    funext fun z => residue_congr_mul (τ z) hx hy
  simp only [local_derivation_defect]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    has_value_at_add _ (R.mul_mem hx (h_le_487 y hy)) (R.mul_mem hy (h_le_487 x hx)), residue_congr_mul _ hx (h_le_487 y hy),
    residue_congr_mul _ hy (h_le_487 x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma derivation_defect_zero_on_adjoin {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, local_derivation_defect D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : local_derivation_defect D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact local_derivation_defect_algebra_map D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [local_derivation_defect_add D τ ζ j hdiff h_le_487 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [logarithmic_derivative_product_error D τ ζ j hdiff h_le_487 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma local_derivation_defect_eval_section (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, local_derivation_defect D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (com_102 : ∀ S : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    local_derivation_defect D τ ζ j (eval_section_at_point ξ t S) = (τ ζ).val (eval_section_at_point ξ t (Polynomial.derivative S)) * local_derivation_defect D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [eval_const_1, eval_section_zero, hξ, place_val_zero]
  | add p q hp hq =>
    rw [eval_section_add, local_derivation_defect_add D τ ζ j hdiff h_le_487 (com_102 p) (com_102 q), hp, hq, Polynomial.derivative_add,
      eval_section_add, has_value_at_add _ (com_102 _) (com_102 _)]
    ring
  | monomial m a ih =>
    have hp := com_102 (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, eval_section_mul_x, logarithmic_derivative_product_error D τ ζ j hdiff h_le_487 hp ht, ih, derivative_mul_x,
      eval_section_add, eval_section_mul_x, has_value_at_add _ (R.mul_mem (com_102 _) ht) hp, residue_congr_mul _ (com_102 _) ht]
    ring

end square_corner_absolute_value_condition

theorem continuous_derivative_estimate : core_evaluation_condition := by
  intro h_loc_5826 h_loc_12715 k K _ _ _ _ n ξ t Δ Z int_109 D hD
  obtain ⟨-, -, hδ, com_102, -⟩ := h_loc_5826 k K n ξ t Δ Z int_109
  obtain ⟨-, -, orbit_height⟩ := h_loc_12715 k K n ξ t Δ Z int_109
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := int_109
  set δ := MvPolynomial.aeval ξ Δ with h_arg_13908
  have com_102 : ∀ S, eval_section_at_point ξ t S ∈ localized_coordinate_algebra ξ t Δ := fun S => (com_102 S).1
  have ht : t ∈ localized_coordinate_algebra ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ localized_coordinate_algebra ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ localized_coordinate_algebra ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ localized_coordinate_algebra ξ t Δ := Algebra.subset_adjoin
  have hP0 : eval_section_at_point ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_loc_9115 : eval_section_at_point ξ t b * eval_section_at_point ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (eval_section_at_point ξ t) hab
    rwa [eval_section_add, eval_section_mul, eval_section_mul, hP0, mul_zero, zero_add, eval_const_1] at this
  have h_loc_2696 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : eval_section_at_point ξ t (Polynomial.derivative P) * (eval_section_at_point ξ t b * δ⁻¹) = 1 := by
    rw [← h_loc_2696, ← h_loc_9115]
    ring
  have h_le_487 : ∀ j, ∀ s ∈ localized_coordinate_algebra ξ t Δ, D j s ∈ localized_coordinate_algebra ξ t Δ := by
    intro j
    have h_ne_zero_305 : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ localized_coordinate_algebra ξ t Δ := fun a =>
      derivation_mem_of_mem_simple_adjoin (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (aeval_mem_intermediate_field ξ a)
    have h_loc_9617 : D j t ∈ localized_coordinate_algebra ξ t Δ := by
      have h := section_derivation_remainder_mem (D j) ξ t h_ne_zero_305 ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(eval_section_at_point ξ t (Polynomial.derivative P) * D j t) * (eval_section_at_point ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (com_102 b) hinv))
    have h_mem_583 : D j δ⁻¹ ∈ localized_coordinate_algebra ξ t Δ := by
      have h := congrArg (D j) h_loc_2696
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * h_loc_2696
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (h_ne_zero_305 Δ))
    intro s hs
    refine derivation_mem_of_mem_simple_adjoin (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact h_loc_9617
    · exact h_mem_583
    · simpa using h_ne_zero_305 (MvPolynomial.X i)
  intro s hs j
  refine ⟨h_le_487 j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ localized_coordinate_algebra ξ t Δ, DifferentiableAt ℂ (TorusCoordinateRealization.val s ∘ τ) ζ := fun s hs =>
    ((orbit_height s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, local_derivation_defect (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have exi_115 : TorusCoordinateRealization.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : Space_1 n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have h_loc_10773 : (fun z : Space_1 n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [local_derivation_defect]
    rw [exi_115.fderiv_eq, h_loc_10773, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [drop_nonpos_of_zero_direction, val_100]
    · simp [drop_nonpos_of_zero_direction, h, place_val_zero]
  have exists_mvpolynomial_of_bivariate : ∀ a, local_derivation_defect (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    derivation_defect_zero_on_adjoin (D j) τ ζ j hdiff (h_le_487 j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (aeval_mem_intermediate_field ξ a)
  have h_loc_14325 : (τ ζ).val (eval_section_at_point ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [residue_congr_mul _ (com_102 _) (Subalgebra.mul_mem _ (com_102 b) hinv), h0, zero_mul, val_100] at this
    exact zero_ne_one this
  have hdt : local_derivation_defect (D j) τ ζ j t = 0 := by
    have h := local_derivation_defect_eval_section (D j) τ ζ j hdiff (h_le_487 j) ξ t exists_mvpolynomial_of_bivariate com_102 ht P
    rw [hP0, interpolant_error_le (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h_loc_14325
  have h_loc_4709 : local_derivation_defect (D j) τ ζ j δ⁻¹ = 0 := by
    have h_le_8008 : δ ∈ localized_coordinate_algebra ξ t Δ := Algebra.adjoin_le hrange (aeval_mem_intermediate_field ξ Δ)
    have h := logarithmic_derivative_product_error (D j) τ ζ j hdiff (h_le_487 j) h_le_8008 hinv
    rw [h_loc_2696, interpolant_derivation_defect (D j) τ ζ j, exists_mvpolynomial_of_bivariate Δ, mul_zero, add_zero] at h
    have h_ne_zero_733 : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val h_loc_2696
      rw [residue_congr_mul _ h_le_8008 hinv, h0, zero_mul, val_100] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left h_ne_zero_733
  have szp_100 := derivation_defect_zero_on_adjoin (D j) τ ζ j hdiff (h_le_487 j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, h_loc_4709, hξ i]) hs
  exact sub_eq_zero.1 szp_100

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
