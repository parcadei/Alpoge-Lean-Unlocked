import P.ModelLiftingPrinciples_M96061

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1

namespace w_arith.dyadic_derivation_condition.FieldPolynomialRelations_1

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem aeval_scaled_algebra_map_of_homogeneous {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← exists_weighted_homogeneous_monic_relation, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def homogenize_first_variable (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem homogenize_first_variable_is_homogeneous (P : MvPolynomial (Fin (M + 1)) k) :
    (homogenize_first_variable P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem aeval_homogenize_of_first_eq_one {v : Fin (M + 1) → F} (wed_100 : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (homogenize_first_variable P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [homogenize_first_variable, wed_100, map_sum]

theorem aeval_normalized_eq (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (homogenize_first_variable P) := by
  rw [← aeval_homogenize_of_first_eq_one (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    aeval_scaled_algebra_map_of_homogeneous (homogenize_first_variable_is_homogeneous P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def represents_fraction (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem represents_fraction_add {a b : K} {PQ h_arg_638 : MvPolynomial σ k × MvPolynomial σ k} (ha : represents_fraction x v a PQ)
    (hb : represents_fraction x v b h_arg_638) :
    represents_fraction x v (a + b) (PQ.1 * h_arg_638.2 + h_arg_638.1 * PQ.2, PQ.2 * h_arg_638.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x h_arg_638.2 * ha.2 + aeval x PQ.2 * hb.2

theorem represents_fraction_mul_cubic {a b : K} {PQ h_arg_638 : MvPolynomial σ k × MvPolynomial σ k} (ha : represents_fraction x v a PQ)
    (hb : represents_fraction x v b h_arg_638) : represents_fraction x v (a * b) (PQ.1 * h_arg_638.1, PQ.2 * h_arg_638.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x h_arg_638.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem represents_fraction_neg {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : represents_fraction x v a PQ) :
    represents_fraction x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem represents_fraction_const (c : k) : represents_fraction x v (algebraMap k K c) (C c, 1) := by
  simp [represents_fraction]

theorem represents_fraction_variable (i : σ) : represents_fraction x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [represents_fraction]

variable (k x v) in
def matrix_relates_families : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem eval_div_eq_of_represents_fraction (wed_100 : matrix_relates_families k x v) {a : K} {PQ h_arg_638 : MvPolynomial σ k × MvPolynomial σ k}
    (h : represents_fraction x v a PQ) (h' : represents_fraction x v a h_arg_638) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v h_arg_638.1 / aeval v h_arg_638.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := wed_100 (PQ.1 * h_arg_638.2 - h_arg_638.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def coordinate_subring_2 : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, represents_fraction x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, represents_fraction_mul_cubic ha hb⟩
  one_mem' := ⟨(1, 1), by simp [represents_fraction]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, represents_fraction_add ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [represents_fraction]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, represents_fraction_neg ha⟩

theorem fraction_condition_iff_exists_representation {a : K} :
    a ∈ coordinate_subring_2 k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, represents_fraction x v a PQ :=
  Iff.rfl

variable (k x v) in
def exists_affine_germ_fraction (a : coordinate_subring_2 k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (fraction_condition_iff_exists_representation.mp a.2).choose

theorem germ_fraction_spec (a : coordinate_subring_2 k x v) : represents_fraction x v a (exists_affine_germ_fraction k x v a) :=
  (fraction_condition_iff_exists_representation.mp a.2).choose_spec

variable (k x v) in
def coordinate_specialization_1 (a : coordinate_subring_2 k x v) : F := aeval v (exists_affine_germ_fraction k x v a).1 / aeval v (exists_affine_germ_fraction k x v a).2

theorem fraction_eq_eval_div_eval (wed_100 : matrix_relates_families k x v) {a : coordinate_subring_2 k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : represents_fraction x v a PQ) :
    coordinate_specialization_1 k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  eval_div_eq_of_represents_fraction wed_100 (germ_fraction_spec a) h

def field_point_of_matrix (wed_100 : matrix_relates_families k x v) : FieldValuedPoint K F where
  A := coordinate_subring_2 k x v
  φ :=
    { toFun := coordinate_specialization_1 k x v
      map_one' := by
        rw [fraction_eq_eval_div_eval wed_100 (a := 1) (PQ := (1, 1)) (by simp [represents_fraction])]
        simp
      map_mul' := fun a b => by
        rw [fraction_eq_eval_div_eval wed_100 (represents_fraction_mul_cubic (germ_fraction_spec a) (germ_fraction_spec b)), coordinate_specialization_1,
          coordinate_specialization_1, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [fraction_eq_eval_div_eval wed_100 (a := 0) (PQ := (0, 1)) (by simp [represents_fraction])]
        simp
      map_add' := fun a b => by
        rw [fraction_eq_eval_div_eval wed_100 (represents_fraction_add (germ_fraction_spec a) (germ_fraction_spec b)), coordinate_specialization_1,
          coordinate_specialization_1, div_add_div _ _ (germ_fraction_spec a).1 (germ_fraction_spec b).1]
        simp only [map_mul, map_add]
        ring }

theorem map_eq_fraction_of_represents (wed_100 : matrix_relates_families k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : represents_fraction x v a PQ) : (field_point_of_matrix wed_100).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (field_point_of_matrix wed_100).A := ⟨PQ, h⟩
  simp only [FieldValuedPoint.val, ha, ↓reduceDIte]
  exact fraction_eq_eval_div_eval wed_100 (a := ⟨a, ha⟩) h

end Fractions

end w_arith.dyadic_derivation_condition.FieldPolynomialRelations_1

namespace w_arith.dyadic_derivation_condition

open FieldPolynomialRelations_1

theorem polynomial_field_result_1 : projective_point_lift_away_from_polynomial := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.integral_comparison_eq ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, homogenize_first_variable (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => homogenize_first_variable_is_homogeneous _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, aeval_homogenize_of_first_eq_one Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have adj_101 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have wed_100 : matrix_relates_families k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [aeval_normalized_eq y h0, hy.2 _ _ (homogenize_first_variable_is_homogeneous P)
        (by rw [aeval_homogenize_of_first_eq_one Y.x_zero]; exact hP), mul_zero]
    refine ⟨field_point_of_matrix wed_100, fun t ht => fraction_condition_iff_exists_representation.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨fraction_condition_iff_exists_representation.mpr ⟨_, represents_fraction_variable i⟩, ?_⟩⟩
    · rw [aeval_normalized_eq y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (adj_101 t ht)
    · rw [map_eq_fraction_of_represents wed_100 (represents_fraction_const c)]
      simp
    · rw [map_eq_fraction_of_represents wed_100 (represents_fraction_variable i)]
      simp [h0]

end w_arith.dyadic_derivation_condition
