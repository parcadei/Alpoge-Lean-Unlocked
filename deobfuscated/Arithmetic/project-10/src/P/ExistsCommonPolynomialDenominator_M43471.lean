module
public import P.CommonFormallyEtaleHypersurfaceChart_M18985

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

namespace PolynomialMonomial
variable {γ Φ B : Type} {s : ℕ}

abbrev extend_variable_index : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def recursive_witt_coordinate_polynomial : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (extend_variable_index (γ := γ) (s := s))).toRingHom

def boolean_variable (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def exists_common_polynomial_denominator (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  recursive_witt_coordinate_polynomial dl ^ a * (boolean_variable false * boolean_variable true) ^ (b + 1)

def auxiliary_variable_polynomial_transform (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (recursive_witt_coordinate_polynomial dl ^ (a - k) * boolean_variable (!j) ^ (b + 1) * boolean_variable j ^ ((b : ℤ) + 1 + z).toNat) * P

def parameter_polynomial_2 (𝓜 : ProjectiveImageCriterion γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map recursive_witt_coordinate_polynomial

def framed_auxiliary_term (𝓜 : ProjectiveImageCriterion γ s Φ B) (a b : ℕ) (κ : AdmissiblePolynomialFamily Φ B s) :
    Tow_100 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => auxiliary_variable_polynomial_transform 𝓜.dl a b 1 κ.side 0 (parameter_polynomial_2 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => auxiliary_variable_polynomial_transform 𝓜.dl a b 2 κ.side 0 (parameter_polynomial_2 𝓜 g * parameter_polynomial_2 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => auxiliary_variable_polynomial_transform 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => auxiliary_variable_polynomial_transform 𝓜.dl a b 1 κ.side (-κ.e i) (parameter_polynomial_2 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => auxiliary_variable_polynomial_transform 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (parameter_polynomial_2 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def framed_auxiliary_polynomial (𝓜 : ProjectiveImageCriterion γ s Φ B) (l D a b : ℕ) (κ : AdmissiblePolynomialFamily Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  auxiliary_variable_polynomial_transform 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (parameter_polynomial_2 𝓜 (𝓜.normalized_coordinate_ratio κ.frame) ^ l * parameter_polynomial_2 𝓜 κ.top ^ D)

def polynomial_family_degree {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def exists_ring_model_of_galois_rat_func (𝓜 : ProjectiveImageCriterion γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s) (l D : ℕ) :
    SeparatingFormFamily γ (Fin s ⊕ Bool) (Tow_100 Φ s) φ where
  D := exists_common_polynomial_denominator 𝓜.dl (l + D + 2) (polynomial_family_degree κ)
  W := 𝓜.W.map recursive_witt_coordinate_polynomial
  z f := framed_auxiliary_term 𝓜 (l + D + 2) (polynomial_family_degree κ) (κ f)
  β f := framed_auxiliary_polynomial 𝓜 l D (l + D + 2) (polynomial_family_degree κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem abs_exponent_le_family_degree {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ polynomial_family_degree κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ polynomial_family_degree κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem order_le_family_degree {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s) (f : φ) : (κ f).N ≤ polynomial_family_degree κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem eval_witt_coordinate_polynomial (q : MvPolynomial (γ ⊕ Fin s) ℤ) : eval_nested_mv_polynomial c x (recursive_witt_coordinate_polynomial q) = eval_nested_mv_polynomial c (x ∘ Sum.inl) q := by
  simp [eval_nested_mv_polynomial, recursive_witt_coordinate_polynomial, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem eval_nested_variable (j : Bool) : eval_nested_mv_polynomial c x (boolean_variable j) = x (.inr j) := by
  simp [eval_nested_mv_polynomial, boolean_variable]

theorem eval_nested_product_pow (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    eval_nested_mv_polynomial c x (exists_common_polynomial_denominator dl a b) = eval_nested_mv_polynomial c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [exists_common_polynomial_denominator, eval_witt_coordinate_polynomial, eval_nested_variable]

theorem eval_nested_mul (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ (P * P') = eval_polynomial_mv_polynomial c x Θ P * eval_polynomial_mv_polynomial c x Θ P' := by
  simp [eval_polynomial_mv_polynomial]

theorem eval_nested_pow_1 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    eval_polynomial_mv_polynomial c x Θ (P ^ n) = eval_polynomial_mv_polynomial c x Θ P ^ n := by
  rw [eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, Polynomial.eval₂_pow]

theorem eval_nested_map_coordinates (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ (P.map recursive_witt_coordinate_polynomial) = eval_polynomial_mv_polynomial c (x ∘ Sum.inl) Θ P := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (eval_witt_coordinate_polynomial c x)

variable {c x Θ}

theorem nested_evaluation_bound (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : eval_polynomial_mv_polynomial c x Θ P = eval_nested_mv_polynomial c (x ∘ Sum.inl) dl ^ k * w) :
    eval_polynomial_mv_polynomial c x Θ (auxiliary_variable_polynomial_transform dl a b k j z P) = eval_nested_mv_polynomial c x (exists_common_polynomial_denominator dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [auxiliary_variable_polynomial_transform, eval_nested_mul, hP, eval_polynomial_mv_polynomial, Polynomial.eval₂_C, eval_nested_product_pow]
  simp only [map_mul, map_pow, eval_witt_coordinate_polynomial, eval_nested_variable, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : ProjectiveImageCriterion γ s Φ B) {v : Φ → S}
  (wed_100 : ∀ f, eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl * v f = eval_polynomial_mv_polynomial c (x ∘ Sum.inl) Θ (𝓜.el f))
include wed_100

theorem nested_evaluation_product_1 (g : Φ) : eval_polynomial_mv_polynomial c x Θ (parameter_polynomial_2 𝓜 g) = eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [parameter_polynomial_2, eval_nested_map_coordinates, wed_100]

theorem tower_eval_clear_denominators (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : AdmissiblePolynomialFamily Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : Tow_100 Φ s) :
    eval_polynomial_mv_polynomial c x Θ (framed_auxiliary_term 𝓜 a b κ i) = eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝓜.dl a b) * κ.tower_1 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (nested_evaluation_bound u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [nested_evaluation_product_1 𝓜 wed_100, pow_one])).trans ?_
    simp [AdmissiblePolynomialFamily.tower_1]
  · refine (nested_evaluation_bound u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eval_nested_mul, nested_evaluation_product_1 𝓜 wed_100, nested_evaluation_product_1 𝓜 wed_100]; ring)).trans ?_
    simp [AdmissiblePolynomialFamily.tower_1]
  · refine (nested_evaluation_bound u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [eval_polynomial_mv_polynomial])).trans ?_
    simp [AdmissiblePolynomialFamily.tower_1]
  · have := hb i
    refine (nested_evaluation_bound u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [nested_evaluation_product_1 𝓜 wed_100, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (nested_evaluation_bound u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [nested_evaluation_product_1 𝓜 wed_100, pow_one])).trans ?_
    rfl

theorem weighted_eval_clear_denominators (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : AdmissiblePolynomialFamily Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    eval_polynomial_mv_polynomial c x Θ (framed_auxiliary_polynomial 𝓜 l D a b κ) = eval_nested_mv_polynomial c x (exists_common_polynomial_denominator 𝓜.dl a b) * κ.local_exponent_sum_sub_correction 𝓜 l D v u := by
  refine (nested_evaluation_bound u hx 𝓜.dl κ.side _ (v (𝓜.normalized_coordinate_ratio κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [eval_nested_mul, eval_nested_pow_1, eval_nested_pow_1, nested_evaluation_product_1 𝓜 wed_100, nested_evaluation_product_1 𝓜 wed_100]; ring)).trans ?_
  simp [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, zpow_neg, inv_pow]

end Eval
end PolynomialMonomial

open PolynomialMonomial in
theorem absolute_value_product_formula : nested_polynomial_ratio_representation := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨exists_ring_model_of_galois_rat_func 𝓜 κ l D, ?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show eval_nested_mv_polynomial c x (exists_common_polynomial_denominator _ _ _) = 0
      rw [eval_nested_product_pow, h, zero_pow (by omega), zero_mul])
    have hW' : eval_polynomial_mv_polynomial c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← eval_nested_map_coordinates]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * eval_polynomial_mv_polynomial c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show eval_polynomial_mv_polynomial c x Θ (Polynomial.derivative (𝓜.W.map recursive_witt_coordinate_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, eval_nested_map_coordinates]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW int_109 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    have h_loc_14607 : IsUnit (eval_nested_mv_polynomial c' x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_loc_23688 := h_loc_14607
    change IsUnit (eval_nested_mv_polynomial c' x (exists_common_polynomial_denominator _ _ _)) at h_loc_23688
    rw [eval_nested_product_pow, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at h_loc_23688
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_loc_23688
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * eval_polynomial_mv_polynomial c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have wed_100 : ∀ f, eval_nested_mv_polynomial c' (x ∘ Sum.inl) 𝓜.dl * v f = eval_polynomial_mv_polynomial c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : eval_polynomial_mv_polynomial c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← eval_nested_map_coordinates]; exact hW
    have hZ' : Z = (κ f).tower_1 𝓜 v u := funext fun i => h_loc_14607.mul_left_cancel ((int_109 i).trans
      (tower_eval_clear_denominators 𝓜 wed_100 u hx (κ f) (by omega) (abs_exponent_le_family_degree κ f) i))
    have hβ' : β = (κ f).local_exponent_sum_sub_correction 𝓜 l D v u := h_loc_14607.mul_left_cancel (hβ.trans
      (weighted_eval_clear_denominators 𝓜 wed_100 u hx (κ f) (by omega) (order_le_family_degree κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' wed_100
  · intro F _ c t ϑ v u hdl hW wed_100 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, eval_nested_mv_polynomial c (x ∘ Sum.inl) 𝓜.dl * v f = eval_polynomial_mv_polynomial c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact wed_100
    have hD : eval_nested_mv_polynomial c x (exists_ring_model_of_galois_rat_func 𝓜 κ l D).D ≠ 0 := by
      show eval_nested_mv_polynomial c x (exists_common_polynomial_denominator _ _ _) ≠ 0
      rw [eval_nested_product_pow, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show eval_polynomial_mv_polynomial c x ϑ (𝓜.W.map recursive_witt_coordinate_polynomial) = 0
      rw [eval_nested_map_coordinates]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact tower_eval_clear_denominators 𝓜 hv' u hx (κ f) (by omega) (abs_exponent_le_family_degree κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact weighted_eval_clear_denominators 𝓜 hv' u hx (κ f) (by omega) (order_le_family_degree κ f)

end w_arith.V.ArithmeticReduction
