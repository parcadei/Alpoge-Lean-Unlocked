module

public import P.FgAdjoinAndIsTranscendenceBasis_M97308

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {θ acc : ℝ} {J : ℕ}

theorem finite_assignment_approximation.transfer [Fintype V'] [DecidableEq V'] {X' Y' : V' → Type} [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : finite_assignment_approximation θ acc J S T) (φ : (∀ v, X' v) → ∀ v, X v)
    (m : (∀ v, X' v) → ℤ) {M : ℝ} (hm : ∀ x, |(m x : ℝ)| ≤ M) (hS : ∀ x, S' x = S (φ x) * m x)
    (hA : ∀ A : ∀ v, X v → Y v → SignType, ∃ A' : ∀ v, X' v → Y' v → SignType, ∀ x,
      signed_transform_bound A' T' x = signed_transform_bound A T (φ x) * m x) : finite_assignment_approximation θ (acc * M) J S' T' := by
  obtain ⟨A, e, W, h⟩ := h
  choose A' hA' using hA
  refine ⟨fun j => A' (A j), e, fun x => W (φ x) * m x, fun x => ?_⟩
  have : θ * S' x - ∑ j, (signed_transform_bound (A' (A j)) T' x : ℝ) / 2 ^ e j - (W (φ x) * m x : ℤ) =
      (θ * S (φ x) - ∑ j, (signed_transform_bound (A j) T (φ x) : ℝ) / 2 ^ e j - W (φ x)) * m x := by
    simp only [hS, hA', sub_mul, sum_mul, div_mul_eq_mul_div, mul_assoc]
    push_cast
    rfl
  rw [this, abs_mul]
  exact mul_le_mul (h _) (hm x) (abs_nonneg _) ((abs_nonneg _).trans (h (φ x)))

theorem finite_assignment_approximation.rename {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : finite_assignment_approximation θ acc J S T) (g : ∀ v, X' v → X v) (e : ∀ v, Y' v ≃ Y v)
    (hS : ∀ x, S' x = S fun v => g v (x v)) (hT : ∀ y, T' y = T fun v => e v (y v)) :
    finite_assignment_approximation θ acc J S' T' := by
  have := h.transfer (S' := S') (T' := T') (fun x v => g v (x v)) 1 (M := 1) (by simp) (by simpa using hS)
    fun A => ⟨fun v x y => A v (g v x) (e v y), fun x => ?_⟩
  · rwa [mul_one] at this
  · simp only [signed_transform_bound, map_sum_bilinear_columns, hT, Pi.one_apply, Int.cast_one, mul_one]
    exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun _ => rfl

protected theorem finite_assignment_approximation.exists_bounded_integer_kernel_generators (h : finite_assignment_approximation θ acc J S T) {U : (∀ v, Z v) → ℚ} (hU : Integral U) {M : ℝ}
    (hM : ∀ z, |(U z : ℝ)| ≤ M) : finite_assignment_approximation θ (acc * M) J (exists_bounded_integer_kernel_generators S U) (exists_bounded_integer_kernel_generators T U) := by
  classical
  choose u hu using hU
  refine h.transfer (fun x v => (x v).1) (fun x => u fun v => (x v).2) (fun x => by simpa [hu] using hM _)
    (fun x => by rw [exists_bounded_integer_kernel_generators, hu]) fun A => ⟨fun v x y => A v x.1 y.1 * if y.2 = x.2 then 1 else 0, fun x => ?_⟩
  have h1 := congrFun (bilinear_columns_prod (fun v a b => (A v a b : ℚ)) (fun v x y => if y = id x then 1 else 0) T U) x
  rw [exists_bounded_integer_kernel_generators, tensor_graph_transform (fun _ _ => 1) (fun _ => id)] at h1
  simp only [signed_transform_bound, SignType.coe_mul, apply_ite (SignType.cast : SignType → ℚ)]
  simpa [hu] using h1.symm

theorem exists_signed_transform [Nonempty V] [Fintype V'] [DecidableEq V'] (f : V → V') (A : ∀ v, X v → Y v → SignType)
    (T : (∀ v, Y v) → ℚ) : ∃ A' : V' → (∀ v, X v) → (∀ v, Y v) → SignType, ∀ x,
      signed_transform_bound (X := fun _ => ∀ v, X v) (Y := fun _ => ∀ v, Y v) A' (push f T) x =
        signed_transform_bound A T fun v => x (f v) v := by
  classical
  rcases isEmpty_or_nonempty (∀ v, Y v) with hY | ⟨⟨y₀⟩⟩
  · have : Nonempty V' := ‹Nonempty V›.map f
    exact ⟨fun _ _ _ => 0, fun x => by simp [signed_transform_bound, map_sum_bilinear_columns]⟩
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0, fun x => ?_⟩
  have hc : ∀ s : V → SignType, ((∏ v, s v : SignType) : ℚ) = ∏ v, (s v : ℚ) := fun s =>
    map_prod (SignType.castHom (α := ℚ)) s univ
  simp only [signed_transform_bound, map_sum_bilinear_columns, hc]
  symm
  refine Fintype.sum_of_injective (fun (y : ∀ v, Y v) (v' : V') (v : V) => if f v = v' then y v else y₀ v)
    ?_ _ _ ?_ ?_
  · intro y y' h
    funext v
    simpa using congrFun (congrFun h (f v)) v
  · intro w hw
    have : ∃ v' v, f v ≠ v' ∧ w v' v ≠ y₀ v := by
      by_contra! hcon
      refine hw ⟨fun v => w (f v) v, funext fun v' => funext fun v => ?_⟩
      by_cases wed_100 : f v = v'
      · simp [← wed_100]
      · simp [wed_100, hcon v' v wed_100]
    obtain ⟨v', v, wed_100, hw⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v') (prod_eq_zero (mem_univ v) (by simp [wed_100, hw]))) _
  · intro y
    rw [prod_comm (s := (univ : Finset V')) (t := (univ : Finset V))]
    simp only [push, ite_true]
    refine congrArg (· * _) (prod_congr rfl fun v _ => ?_)
    rw [prod_eq_single (f v)]
    · simp
    · intro v' _ wed_100
      simp [wed_100.symm]
    · simp

protected theorem finite_assignment_approximation.push [Nonempty V] [Fintype V'] [DecidableEq V'] (h : finite_assignment_approximation θ acc J S T)
    (f : V → V') : finite_assignment_approximation θ acc J (push f S) (push f T) := by
  have := h.transfer (S' := push f S) (T' := push f T) (fun x v => x (f v) v) 1 (M := 1) (by simp)
    (by simp [push]) fun A => by simpa using exists_signed_transform f A T
  rwa [mul_one] at this

theorem finite_assignment_approximation.integral_kernel_estimate [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {H : ℝ}
    (h : finite_assignment_approximation θ acc J S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) (hH : 1 ≤ H) (hT : ∑ y, |(T y : ℝ)| ≤ H) :
    weighted_law_comparison θ acc (J * Fintype.card A) H S T := by
  obtain ⟨B, e, W, h⟩ := h
  refine ⟨Fin J × A, inferInstance, fun p => signed_transform_bound (fun v x y => B p.1 v x (p.2, y)) T,
    fun p => (2 ^ e p.1)⁻¹, W, by simp, fun p => ⟨(signed_transform_tensor_comparison _ _).rational_comparison_of_tensor hH, fun x => ?_⟩, fun x => ?_⟩
  · exact (abs_signed_transform_le_sum _ T x).trans hT
  · have key : ∑ p : Fin J × A, (2 ^ e p.1 : ℝ)⁻¹ * signed_transform_bound (fun v x y => B p.1 v x (p.2, y)) T x =
        ∑ j, (signed_transform_bound (B j) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T) x : ℝ) / 2 ^ e j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      have h1 : signed_transform_bound (B j) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T) x =
          ∑ a, signed_transform_bound (fun v x y => B j v x (a, y)) T x := tensor_transform_column_expansion (fun v a b => (B j v a b : ℚ)) T x
      rw [h1, div_eq_inv_mul, Rat.cast_sum, mul_sum]
    rw [key]
    exact h x

end Ari_102
