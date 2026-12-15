module
public import P.NumberFieldPolynomialCondition_M04412
public import P.ExistsCommonPolynomialDenominator_M43471
public import P.Jump_M35996
public import P.CoefficientHeightMonomialLe_M81379
public import P.EffectiveFormBoundMono_M37342
public import P.ValuationComparisonOfLinearForms_M68225

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.SeparatingFormFamily w_arith.V.ArithmeticReduction w_arith.V.ArithmeticReduction.PolynomialMonomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)
open w_arith.V.EffectiveForm_1.Pol_100.exceptional_of_bounded_monic_relations (effective_form_bound_mono mv_polynomial_mul_bounded_add bounded_pow_1)
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 (bounded_rename_of_le)

namespace polynomial_lift_invariant
open Polynomial

variable {σ : Type}

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded_1]

theorem bounded_of_variable_or_constant : Bounded_1 0 (1 : MvPolynomial σ ℤ) := by
  simp [Bounded_1, MvPolynomial.support_one]

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [Bounded_1, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem height_polynomial_bound_mono {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : height_polynomial_bound a P) :
    height_polynomial_bound b P :=
  ⟨hP.1.trans h, fun k => effective_form_bound_mono h (hP.2 k)⟩

theorem polynomial_as_option_sum {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, Bounded_1 a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    Bounded_1 (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_sum_le_2 _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem height_bound_option_product {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : height_polynomial_bound a P)
    (hQ : height_polynomial_bound b Q) : height_polynomial_bound (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine effective_form_bound_mono (by omega) (polynomial_as_option_sum (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact mv_polynomial_mul_bounded_add (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact bounded_zero_1 _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem height_polynomial_bound_pow {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : height_polynomial_bound a P) (k : ℕ) :
    height_polynomial_bound (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact effective_form_bound_mono (Nat.zero_le _) bounded_of_variable_or_constant
    · exact bounded_zero_1 _
  | succ k ih =>
    rw [pow_succ']
    exact height_polynomial_bound_mono (le_of_eq (by ring)) (height_bound_option_product hP ih)

theorem height_bound_const_mul {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded_1 a c)
    (hP : height_polynomial_bound b P) : height_polynomial_bound (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact mv_polynomial_mul_bounded_add hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem bounded_witt_coordinate {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : Bounded_1 g q) : Bounded_1 g (recursive_witt_coordinate_polynomial q) :=
  bounded_rename_of_le _ h

theorem height_bound_map_witt_coordinates {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : height_polynomial_bound g q) :
    height_polynomial_bound g (q.map recursive_witt_coordinate_polynomial) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact bounded_witt_coordinate (h.2 k)⟩

theorem boolean_polynomial_bounded (j : Bool) : Bounded_1 1 (boolean_variable (γ := γ) (s := s) j) :=
  degree_coeff_bound_variable _

theorem bounded_common_polynomial_denominator {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded_1 g dl) (a b : ℕ) :
    Bounded_1 (a * g + 2 * (b + 1)) (exists_common_polynomial_denominator dl a b) :=
  effective_form_bound_mono (le_of_eq (by ring))
    (mv_polynomial_mul_bounded_add (bounded_pow_1 (bounded_witt_coordinate hdl) a) (bounded_pow_1 (mv_polynomial_mul_bounded_add (boolean_polynomial_bounded false) (boolean_polynomial_bounded true)) (b + 1)))

theorem polynomial_height_growth_bound {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded_1 g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : height_polynomial_bound p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : height_polynomial_bound (a * g + (b + 1) + t + p) (auxiliary_variable_polynomial_transform dl a b k j z P) := by
  have hc : Bounded_1 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (recursive_witt_coordinate_polynomial dl ^ (a - k) * boolean_variable (!j) ^ (b + 1) * boolean_variable j ^ ((b : ℤ) + 1 + z).toNat) :=
    mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (bounded_witt_coordinate hdl) (a - k)) (bounded_pow_1 (boolean_polynomial_bounded _) (b + 1)))
      (bounded_pow_1 (boolean_polynomial_bounded j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact height_polynomial_bound_mono (by omega) (height_bound_const_mul hc hP)

theorem height_polynomial_bound_one : height_polynomial_bound 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using height_polynomial_bound_pow (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact bounded_of_variable_or_constant
    · exact bounded_zero_1 _⟩ 0


theorem height_bound_of_coset [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B} (hM : projective_coset_condition g 𝓜)
    (f : Φ) : height_polynomial_bound g (parameter_polynomial_2 𝓜 f) :=
  height_bound_map_witt_coordinates (hM.2.2.2.1 f)

theorem height_bound_projective_factor [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B}
    (hM : projective_coset_condition g 𝓜) {κ : AdmissiblePolynomialFamily Φ B s} (hκ : admissible_family_condition g κ) (a b : ℕ) (i : Tow_100 Φ s) :
    height_polynomial_bound (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (framed_auxiliary_term 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact polynomial_height_growth_bound hM.2.1 _ (height_polynomial_bound_mono (by omega) (height_bound_of_coset hM _)) (by omega)
  · exact polynomial_height_growth_bound hM.2.1 _ (height_polynomial_bound_mono (by omega)
      (height_bound_option_product (height_bound_of_coset hM f) (height_bound_of_coset hM _))) (by omega)
  · exact polynomial_height_growth_bound hM.2.1 _ (height_polynomial_bound_mono (Nat.zero_le _) height_polynomial_bound_one) (by omega)
  · have := hκ.1 i
    exact polynomial_height_growth_bound hM.2.1 _ (height_polynomial_bound_mono (by omega) (height_bound_of_coset hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact polynomial_height_growth_bound hM.2.1 _ (height_polynomial_bound_mono (by omega) (height_bound_of_coset hM _)) (by omega)

theorem height_bound_projective_polynomial [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B}
    (hM : projective_coset_condition g 𝓜) (κ : AdmissiblePolynomialFamily Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    height_polynomial_bound (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (framed_auxiliary_polynomial 𝓜 l D a b κ) := by
  have hP := height_bound_option_product (height_polynomial_bound_pow (height_bound_of_coset hM (𝓜.normalized_coordinate_ratio κ.frame)) l)
    (height_polynomial_bound_pow (height_bound_of_coset hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have h_loc_2606 := Nat.mul_le_mul_right (2 * g) hD
  exact polynomial_height_growth_bound hM.2.1 _ (height_polynomial_bound_mono (by nlinarith) hP) (by omega)

theorem polynomial_family_degree_le {φ : Type} [Fintype φ] {κ : φ → AdmissiblePolynomialFamily Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, admissible_family_condition g (κ f)) : polynomial_family_degree κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc polynomial_family_degree κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def quadratic_degree_budget (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem admissible_family_size_bound [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ B} (hM : projective_coset_condition g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → AdmissiblePolynomialFamily Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, admissible_family_condition g (κ f)) :
    invariant_family_polynomial_bounds (quadratic_degree_budget g (l + D + 2) (polynomial_family_degree κ)) (exists_ring_model_of_galois_rat_func 𝓜 κ l D) := by
  unfold quadratic_degree_budget
  refine ⟨effective_form_bound_mono (by nlinarith) (bounded_common_polynomial_denominator hM.2.1 _ _),
    height_polynomial_bound_mono (by nlinarith) (height_bound_map_witt_coordinates hM.2.2.1),
    fun f i => height_polynomial_bound_mono (by nlinarith) (height_bound_projective_factor hM (hκ f) _ _ i),
    fun f => height_polynomial_bound_mono (by nlinarith) (height_bound_projective_polynomial hM (κ f) hl hD _ _)⟩

theorem projective_bound_le_double_apply {G : ℕ → ℕ} (hG : Num_100 G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    quadratic_degree_budget g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have h_le_4758 := Nat.mul_le_mul_right g ha
  have h3 : quadratic_degree_budget g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold quadratic_degree_budget; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have abv_100 : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc quadratic_degree_budget g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) abv_100
    _ ≤ G (G g) := h2


end polynomial_lift_invariant

open polynomial_lift_invariant in
theorem polynomial_lift_invariant_holds : polynomial_lift_invariant := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨exists_ring_model_of_galois_rat_func 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : polynomial_family_degree κ ≤ g * (g * g + g) := polynomial_family_degree_le (by have := hM.1; omega) (by omega) hκ
    have hle : quadratic_degree_budget g (l + D + 2) (polynomial_family_degree κ) ≤ G' g :=
      Lift.le hL (i := 2) (projective_bound_le_double_apply hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := admissible_family_size_bound hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨effective_form_bound_mono hle h1, height_polynomial_bound_mono hle h2, fun f i => height_polynomial_bound_mono hle (h3 f i),
      fun f => height_polynomial_bound_mono hle (h4 f)⟩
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

end w_arith.V.EffectiveForm_1.FiniteIndexData
