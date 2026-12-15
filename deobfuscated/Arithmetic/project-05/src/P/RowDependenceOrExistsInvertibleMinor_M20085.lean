module
public import P.ExistsExponentialCountingParameters_M40309

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial w_arith.AmpleCotangent_1
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_smul_of_homogeneous_1 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private def eval_polynomial_direction {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section eval_polynomial_direction
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem directional_eval_add_2 (x y : σ → L) (P Q : MvPolynomial σ k) :
    eval_polynomial_direction x y (P + Q) = eval_polynomial_direction x y P + eval_polynomial_direction x y Q := by
  simp [eval_polynomial_direction, mul_add, Finset.sum_add_distrib]

private theorem eval_direction_sub (x y : σ → L) (P Q : MvPolynomial σ k) :
    eval_polynomial_direction x y (P - Q) = eval_polynomial_direction x y P - eval_polynomial_direction x y Q := by
  simp [eval_polynomial_direction, mul_sub, Finset.sum_sub_distrib]

private theorem directional_eval_mul_2 (x y : σ → L) (P Q : MvPolynomial σ k) :
    eval_polynomial_direction x y (P * Q) = aeval x P * eval_polynomial_direction x y Q + aeval x Q * eval_polynomial_direction x y P := by
  simp only [eval_polynomial_direction, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem eval_direction_variable [DecidableEq σ] (x y : σ → L) (i : σ) :
    eval_polynomial_direction x y (X i : MvPolynomial σ k) = y i := by
  simp only [eval_polynomial_direction, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem eval_direction_constant (x y : σ → L) (c : k) : eval_polynomial_direction x y (C c : MvPolynomial σ k) = 0 := by
  simp [eval_polynomial_direction]

private theorem directional_eval_rename [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : eval_polynomial_direction x y (rename f P) = eval_polynomial_direction (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, eval_direction_constant, eval_direction_constant]
  | add p q hp hq => rw [map_add, directional_eval_add_2, directional_eval_add_2, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, directional_eval_mul_2, directional_eval_mul_2, eval_direction_variable, eval_direction_variable, hp, aeval_rename]
    simp

end eval_polynomial_direction

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem sum_over_fibers_1 {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (one_le_valuation_of_integral_ratios S r (l, κ)) := by
  rw [← (one_le_valuation_of_integral_ratios S r).sum_comp, Fintype.sum_prod_type]

private theorem mem_column_support_iff {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : column_condition S} :
    one_le_valuation_of_integral_ratios S r (l, κ') ∈ induced_index_set Λ (one_le_valuation_of_integral_ratios S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [induced_index_set, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem interior_of_induced_index_set {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : Interior_1 (induced_index_set (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (one_le_valuation_of_integral_ratios S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : one_le_valuation_of_integral_ratios S r (o, κ) ∈ induced_index_set (S := S) Λ (one_le_valuation_of_integral_ratios S r (o, κ)) := mem_column_support_iff.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra eva_108
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 eva_108
  have : one_le_valuation_of_integral_ratios S r (l, none) ∈ induced_index_set (S := S) Λ (one_le_valuation_of_integral_ratios S r (o, none)) := mem_column_support_iff.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem row_100 (l : Fin (r + 1)) (κ : column_condition S) (l' : Fin (r + 1)) (κ' : column_condition S) :
    x (one_le_valuation_of_integral_ratios S r (l, κ)) * x (one_le_valuation_of_integral_ratios S r (l', κ')) = x (one_le_valuation_of_integral_ratios S r (l, κ')) * x (one_le_valuation_of_integral_ratios S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem aeval_column_eq_zero (i : ι) (κ : column_condition S) : aeval (fun m => x (one_le_valuation_of_integral_ratios S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem mul_den_eq_coord_sq (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t)) * x (one_le_valuation_of_integral_ratios S r (b, den s t)) = x (one_le_valuation_of_integral_ratios S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, rational_shadow_estimate, Y, exists_exponential_counting_parameters, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, rational_shadow_estimate, Y, exists_exponential_counting_parameters, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem measure_coordinate_estimate {b : Fin (r + 1)} (hb : x (one_le_valuation_of_integral_ratios S r (b, none)) ≠ 0) (κ : column_condition S) :
    x (one_le_valuation_of_integral_ratios S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (one_le_valuation_of_integral_ratios S r (b, some (s, 0))) * x (one_le_valuation_of_integral_ratios S r (b, some (s, 1))) ≠ 0 := by
      have := mul_den_eq_coord_sq hx b s 0
      simp only [exists_exponential_counting_parameters, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (one_le_valuation_of_integral_ratios S r (b, some (s, 2))) * x (one_le_valuation_of_integral_ratios S r (b, some (s, 3))) ≠ 0 := by
      have := mul_den_eq_coord_sq hx b s 1
      simp only [exists_exponential_counting_parameters, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem row_relation_of_degree_bound {o : Fin (r + 1)} (ho : x (one_le_valuation_of_integral_ratios S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : column_condition S}
    (hb : x (one_le_valuation_of_integral_ratios S r (b, κ)) ≠ 0) : x (one_le_valuation_of_integral_ratios S r (b, none)) ≠ 0 := by
  intro h
  have := row_100 hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem tangent_equations_of_mem {y : Fin (dim S r + 1) → L} (hxy : Tangent_1 (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : column_condition S) (l' : Fin (r + 1)) (κ' : column_condition S) :
    y (one_le_valuation_of_integral_ratios S r (l, κ)) * x (one_le_valuation_of_integral_ratios S r (l', κ')) + x (one_le_valuation_of_integral_ratios S r (l, κ)) * y (one_le_valuation_of_integral_ratios S r (l', κ')) -
      y (one_le_valuation_of_integral_ratios S r (l, κ')) * x (one_le_valuation_of_integral_ratios S r (l', κ)) - x (one_le_valuation_of_integral_ratios S r (l, κ')) * y (one_le_valuation_of_integral_ratios S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change eval_polynomial_direction x y _ = 0 at this
  simp only [eqns, Y, eval_direction_sub, directional_eval_mul_2, eval_direction_variable, aeval_X] at this
  linear_combination this

private theorem tangent_equations {y : Fin (dim S r + 1) → L} (hxy : Tangent_1 (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (one_le_valuation_of_integral_ratios S r (o, none)) ≠ 0) :
    Tangent_1 ρ (fun m => x (one_le_valuation_of_integral_ratios S r (m, none))) (fun m => y (one_le_valuation_of_integral_ratios S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨aeval_column_eq_zero (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change eval_polynomial_direction x y _ = 0 at this
  simp only [eqns] at this
  rw [directional_eval_rename] at this
  exact this

private theorem log_value_add_smul (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    logValue_1 M c Λ b X (fun m => W m + t * X m) = logValue_1 M c Λ b X W + t * logValue_1 M c Λ b X X := by
  simp only [logValue_1]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem coordinate_relation_of_eqns (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : HomogeneousCoefficientSystem ρ) {o : Fin (r + 1)}
    (h_loc_3064 : ω.Λ o = ∅) (ho : x (one_le_valuation_of_integral_ratios S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : column_condition S}
    (hj : x (one_le_valuation_of_integral_ratios S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    logValue_1 (ω.M + 1) (coeff ω (sum_index_equiv_1 S ω.g (.inl a)) (one_le_valuation_of_integral_ratios S r (b, κ))) (induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, κ)))
      (one_le_valuation_of_integral_ratios S r (b, κ)) x y =
    logValue_1 ω.M (ω.c a b) (ω.Λ b) b (fun m => x (one_le_valuation_of_integral_ratios S r (m, none)))
      (fun m => y (one_le_valuation_of_integral_ratios S r (m, κ)) * x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, κ))) := by
  have h_le_6741 := row_relation_of_degree_bound hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (one_le_valuation_of_integral_ratios S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => aeval_column_eq_zero hx i none) ⟨o, h_loc_3064, ho⟩ b h_le_6741
  have hcol : (x ∘ fun m => one_le_valuation_of_integral_ratios S r (m, κ)) =
      (x (one_le_valuation_of_integral_ratios S r (b, κ)) / x (one_le_valuation_of_integral_ratios S r (b, none))) • fun m => x (one_le_valuation_of_integral_ratios S r (m, none)) := by
    funext m
    have := row_100 hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if one_le_valuation_of_integral_ratios S r (l, κ) ∈ induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, κ)) then
      x (one_le_valuation_of_integral_ratios S r (b, κ)) / x (one_le_valuation_of_integral_ratios S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (mem_column_support_iff.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := row_100 hx l κ b none
      have hlo_200 := hunit l hl
      have h_loc_1527 := measure_coordinate_estimate hx hlo_200 κ
      rw [div_eq_div_iff h_loc_1527 hlo_200]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases mem_column_support_iff.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (sum_index_equiv_1 S ω.g (.inl a)) (one_le_valuation_of_integral_ratios S r (b, κ)) (one_le_valuation_of_integral_ratios S r (l, κ'))) *
      (if one_le_valuation_of_integral_ratios S r (l, κ') ∈ induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, κ)) then x (one_le_valuation_of_integral_ratios S r (b, κ)) / x (one_le_valuation_of_integral_ratios S r (l, κ')) else 1) *
      y (one_le_valuation_of_integral_ratios S r (l, κ')) = x (one_le_valuation_of_integral_ratios S r (b, κ)) ^ (ω.M + 2) / x (one_le_valuation_of_integral_ratios S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (one_le_valuation_of_integral_ratios S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (l, none)) else 1) *
        (y (one_le_valuation_of_integral_ratios S r (l, κ)) * x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, column_relation_polynomial, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, column_relation_polynomial, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      aeval_smul_of_homogeneous_1 (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [logValue_1]
  rw [sum_over_fibers_1, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ h_le_6741), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ h_le_6741)]
  ring

private theorem denominator_relation_of_eqns (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : HomogeneousCoefficientSystem ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (height_bihomogeneous_le : ∀ κ, x (one_le_valuation_of_integral_ratios S r (b, κ)) ≠ 0) (κ : column_condition S) (y : Fin (dim S r + 1) → L) :
    logValue_1 (ω.M + 1) (coeff ω (sum_index_equiv_1 S ω.g (.inr (s, t))) (one_le_valuation_of_integral_ratios S r (b, κ))) (induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, κ)))
      (one_le_valuation_of_integral_ratios S r (b, κ)) x y =
    y (one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t)) / x (one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t)) - y (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, none)) := by
  have eva_108 : (b, (none : column_condition S)) ≠ (b, exists_exponential_counting_parameters s t) := by simp [exists_exponential_counting_parameters]
  simp only [logValue_1]
  rw [Fintype.sum_eq_add (one_le_valuation_of_integral_ratios S r (b, none)) (one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t)) ((one_le_valuation_of_integral_ratios S r).injective.ne eva_108) ?_]
  · have hnd := mul_den_eq_coord_sq hx b s t
    have h0 := height_bihomogeneous_le none
    have hn := height_bihomogeneous_le (exists_exponential_counting_parameters s t)
    have hj := height_bihomogeneous_le κ
    rcases κ with _ | h_ne_zero_319
    · have e1 : (if one_le_valuation_of_integral_ratios S r (b, none) ∈ induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, none)) then
          x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t) ∉ induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, none)) := by
        rw [mem_column_support_iff]; simp [exists_exponential_counting_parameters]
      have hd : x (one_le_valuation_of_integral_ratios S r (b, den s t)) = x (one_le_valuation_of_integral_ratios S r (b, none)) ^ 2 / x (one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, column_constraint_polynomial, if_true, Ne.symm eva_108, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : one_le_valuation_of_integral_ratios S r (b, none) ∈ induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, some h_ne_zero_319)) := mem_column_support_iff.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : one_le_valuation_of_integral_ratios S r (b, exists_exponential_counting_parameters s t) ∈ induced_index_set ω.Λ (one_le_valuation_of_integral_ratios S r (b, some h_ne_zero_319)) := mem_column_support_iff.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, column_constraint_polynomial, if_true, Ne.symm eva_108, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective j
    have h_loc_21736 : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, exists_exponential_counting_parameters s t) := fun h => h2 (by rw [h])
    simp [coeff, column_constraint_polynomial, h_loc_21736, h2']

private theorem tangent_coordinate_relation {y : Fin (dim S r + 1) → L} (hxy : Tangent_1 (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : column_condition S} (h_le_6741 : x (one_le_valuation_of_integral_ratios S r (b, none)) ≠ 0) (hj : x (one_le_valuation_of_integral_ratios S r (b, κ)) ≠ 0) :
    (fun m => y (one_le_valuation_of_integral_ratios S r (m, κ)) * x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, κ))) =
      fun m => y (one_le_valuation_of_integral_ratios S r (m, none)) + (y (one_le_valuation_of_integral_ratios S r (b, κ)) / x (one_le_valuation_of_integral_ratios S r (b, κ)) -
        y (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, none))) * x (one_le_valuation_of_integral_ratios S r (m, none)) := by
  funext m
  have Mi := row_100 (fun i => (hxy.2 i).1) m κ b none
  have D := tangent_equations_of_mem hxy m κ b none
  have key : y (one_le_valuation_of_integral_ratios S r (m, κ)) * x (one_le_valuation_of_integral_ratios S r (b, none)) * x (one_le_valuation_of_integral_ratios S r (b, none)) =
      y (one_le_valuation_of_integral_ratios S r (m, none)) * x (one_le_valuation_of_integral_ratios S r (b, none)) * x (one_le_valuation_of_integral_ratios S r (b, κ)) +
      (y (one_le_valuation_of_integral_ratios S r (b, κ)) * x (one_le_valuation_of_integral_ratios S r (b, none)) - x (one_le_valuation_of_integral_ratios S r (b, κ)) * y (one_le_valuation_of_integral_ratios S r (b, none))) *
        x (one_le_valuation_of_integral_ratios S r (m, none)) := by
    linear_combination x (one_le_valuation_of_integral_ratios S r (b, none)) * D - y (one_le_valuation_of_integral_ratios S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ h_le_6741, key]
  field_simp

end Values

theorem homogeneous_coeff_fin_succ (ω : HomogeneousCoefficientSystem ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (sum_index_equiv_1 S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, column_relation_polynomial]
    split_ifs
    · have h := (isHomogeneous_X k (one_le_valuation_of_integral_ratios S r (((one_le_valuation_of_integral_ratios S r).symm j).1, ((one_le_valuation_of_integral_ratios S r).symm j).2))).mul
        ((ω.homogeneous a ((one_le_valuation_of_integral_ratios S r).symm j).1 ((one_le_valuation_of_integral_ratios S r).symm j').1).rename_isHomogeneous
          (f := fun m => one_le_valuation_of_integral_ratios S r (m, ((one_le_valuation_of_integral_ratios S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, column_constraint_polynomial]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem interior_coordinate_ne_zero (ω : HomogeneousCoefficientSystem ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior_1 (induced_index_set ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ induced_index_set ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, h_loc_3064, ho⟩ := interior_of_induced_index_set hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective b
  have h_le_6741 := row_relation_of_degree_bound hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective l
  rcases mem_column_support_iff.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact measure_coordinate_estimate hx (ω.unit L _ (fun i => aeval_column_eq_zero hx i none) ⟨o, h_loc_3064, ho⟩ b h_le_6741 l hl) κ'
  · exact measure_coordinate_estimate hx h_le_6741 κ'

theorem interior_chart_equation (ω : HomogeneousCoefficientSystem ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior_1 (induced_index_set ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    logValue_1 (ω.M + 1) (coeff ω a b) (induced_index_set ω.Λ b) b x x = 0 := by
  obtain ⟨o, h_loc_3064, ho⟩ := interior_of_induced_index_set hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective b
  obtain ⟨a, rfl⟩ := (sum_index_equiv_1 S ω.g).surjective a
  have h_le_6741 := row_relation_of_degree_bound hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [coordinate_relation_of_eqns hx ω h_loc_3064 ho a hb]
    have : (fun m => x (one_le_valuation_of_integral_ratios S r (m, κ)) * x (one_le_valuation_of_integral_ratios S r (b, none)) / x (one_le_valuation_of_integral_ratios S r (b, κ))) =
        fun m => x (one_le_valuation_of_integral_ratios S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact row_100 hx m κ b none
    rw [this]
    exact ω.split_coordinate_poly L _ (fun i => aeval_column_eq_zero hx i none) ⟨o, h_loc_3064, ho⟩ a b h_le_6741
  · rw [denominator_relation_of_eqns hx ω s t (measure_coordinate_estimate hx h_le_6741), div_self (measure_coordinate_estimate hx h_le_6741 _), div_self h_le_6741, sub_self]

theorem tangent_chart_identity (ω : HomogeneousCoefficientSystem ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : Tangent_1 (eqns (S := S) ρ) x y) (hint : Interior_1 (induced_index_set ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    logValue_1 (ω.M + 1) (coeff ω a b) (induced_index_set ω.Λ b) b x y = logValue_1 (ω.M + 1) (coeff ω a b') (induced_index_set ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, h_loc_3064, ho⟩ := interior_of_induced_index_set hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective b'
  obtain ⟨a, rfl⟩ := (sum_index_equiv_1 S ω.g).surjective a
  have h_le_6741 := row_relation_of_degree_bound hx ho hb
  have h_loc_3194 := row_relation_of_degree_bound hx ho hb'
  have hX : ∀ i, aeval (fun m => x (one_le_valuation_of_integral_ratios S r (m, none))) (ρ i) = 0 := fun i => aeval_column_eq_zero hx i none
  rcases a with a | ⟨s, t⟩
  · rw [coordinate_relation_of_eqns hx ω h_loc_3064 ho a hb, coordinate_relation_of_eqns hx ω h_loc_3064 ho a hb', tangent_coordinate_relation hxy h_le_6741 hb, tangent_coordinate_relation hxy h_loc_3194 hb',
      log_value_add_smul, log_value_add_smul, ω.split_coordinate_poly L _ hX ⟨o, h_loc_3064, ho⟩ a b h_le_6741,
      ω.split_coordinate_poly L _ hX ⟨o, h_loc_3064, ho⟩ a b' h_loc_3194, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (tangent_equations hxy ho) ⟨o, h_loc_3064, ho⟩ a b b' h_le_6741 h_loc_3194
  · rw [denominator_relation_of_eqns hx ω s t (measure_coordinate_estimate hx h_le_6741), denominator_relation_of_eqns hx ω s t (measure_coordinate_estimate hx h_loc_3194)]
    have Mi := row_100 hx b (exists_exponential_counting_parameters s t) b' none
    have D := tangent_equations_of_mem hxy b (exists_exponential_counting_parameters s t) b' none
    rw [div_sub_div _ _ (measure_coordinate_estimate hx h_le_6741 _) h_le_6741, div_sub_div _ _ (measure_coordinate_estimate hx h_loc_3194 _) h_loc_3194,
      div_eq_div_iff (mul_ne_zero (measure_coordinate_estimate hx h_le_6741 _) h_le_6741) (mul_ne_zero (measure_coordinate_estimate hx h_loc_3194 _) h_loc_3194)]
    linear_combination x (one_le_valuation_of_integral_ratios S r (b, none)) * x (one_le_valuation_of_integral_ratios S r (b', exists_exponential_counting_parameters s t)) * D -
      (y (one_le_valuation_of_integral_ratios S r (b, none)) * x (one_le_valuation_of_integral_ratios S r (b', exists_exponential_counting_parameters s t)) + y (one_le_valuation_of_integral_ratios S r (b', exists_exponential_counting_parameters s t)) * x (one_le_valuation_of_integral_ratios S r (b, none))) * Mi

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
