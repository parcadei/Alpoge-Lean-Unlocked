module

public import P.NormKroneckerEqMul_M36827
public import P.NonemptyMonotoneSubspacePair_M65924

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

theorem relative_rank_submodular (M : RelativeSubmoduleMeasure.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toint_102.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.rel_sup_right_1 Y K, ← M.rel_sup_right_1 (X ⊔ K)]
    refine (M.rel_monotone_left (sup_le_sup le_sup_left le_sup_left) K).trans (M.rel_triangle_1 _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_right_1 X K, ← M.rel_sup_right_1 Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.rel_antitone_right_1 _ (sup_le hY le_sup_right)) _)) _

theorem le_of_exp_mul_le_add {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def regular_product_compatible (r₁ : FinitelyGeneratedRelAlgClosedBase C R) (r₂ : FinitelyGeneratedRelAlgClosedBase C' R') (r : FinitelyGeneratedRelAlgClosedBase (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def regular_field_matrix_condition (r : FinitelyGeneratedRelAlgClosedBase C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (Sum.elim (norm_kronecker_eq_mul c a) (norm_kronecker_eq_mul 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v + Fintype.card μ

def regular_coordinate_relation (r : FinitelyGeneratedRelAlgClosedBase C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (norm_kronecker_eq_mul (-c) b) (norm_kronecker_eq_mul 0 fun _ : μ => r₀)) (norm_kronecker_eq_mul 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : FinitelyGeneratedRelAlgClosedBase C R} {r₂ : FinitelyGeneratedRelAlgClosedBase C' R'} {r : FinitelyGeneratedRelAlgClosedBase (C × C') (R × R')}

theorem regular_product_compatible.norm_kronecker_eq_mul (h : regular_product_compatible r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (norm_kronecker_eq_mul 0 fun k : κ × κ' => (b k.1, b' k.2)) (norm_kronecker_eq_mul 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) m * r₂.N (norm_kronecker_eq_mul 0 b') (norm_kronecker_eq_mul 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [MatrixSpans.norm_kronecker_eq_mul, Tag.mul, add_zero]
  rfl

theorem matrix_norm_shift {r : FinitelyGeneratedRelAlgClosedBase C R} (hs : r.MatrixNormScaling) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (norm_kronecker_eq_mul c a) m : ℝ) = Real.exp c * r.N b (norm_kronecker_eq_mul 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [norm_kronecker_eq_mul, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {h_loc_21981 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : MonotoneSubspacePair r)

omit [DecidableEq μ] in
theorem test_columns_kronecker_one_1 (hb' : ∀ u j, r.regular_function_pair_condition (u, a' j) (u, h_loc_21981)) (h : ℝ) (k₀ : Tag (R × R')) :
    exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, a' i.2)) ≤
      exists_independent_test_columns (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, h_loc_21981)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine test_columns_le_of_span _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, norm_kronecker_eq_mul, e] using tagged_subspace_le_sup ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem regular_image_join_bound (hb : ∀ i u', r.regular_function_pair_condition (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, a' i.2)) ≤
      exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine test_columns_le_of_span _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, norm_kronecker_eq_mul, e] using tagged_subspace_le_sup ρ (hb i.1 (a' i.2)) h k₀

def paired_coordinate_family (c₀ : C) (h_loc_21981 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, h_loc_21981)) fun i => (c₀, a' i.2)

theorem independent_kronecker_columns (h : ℝ) :
    exists_independent_test_columns (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ norm_kronecker_eq_mul h (paired_coordinate_family c₀ h_loc_21981 a a' μ μ')) =
      exists_independent_test_columns (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, h_loc_21981)) ⊔
        exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (c₀, a' i.2)) := by
  rw [← test_columns_append_eq_sup]
  congr 1
  funext i
  cases i <;> rfl

theorem independent_columns_scaling_bound (h : ℝ) :
    exists_independent_test_columns (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (norm_kronecker_eq_mul h a) (norm_kronecker_eq_mul 0 fun _ : μ => c₀) i.1).mul (Sum.elim (norm_kronecker_eq_mul h a') (norm_kronecker_eq_mul 0 fun _ : μ' => h_loc_21981) i.2)) ≤
      (exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul (h + h) fun i => (a i.1, a' i.2)) ⊔
        exists_independent_test_columns (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ norm_kronecker_eq_mul h (paired_coordinate_family c₀ h_loc_21981 a a' μ μ'))) ⊔
        exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ norm_kronecker_eq_mul 0 fun _ => (c₀, h_loc_21981)) := by
  rw [independent_kronecker_columns]
  refine test_columns_le ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, norm_kronecker_eq_mul, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (column_image_le_matrix_image _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (column_image_le_matrix_image _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (column_image_le_matrix_image _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (column_image_le_matrix_image _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem regular_product_norm_comparison (hs : r.MatrixNormScaling) (hm : regular_product_compatible r₁ r₂ r) (hp : regular_field_matrix_condition r₁ c₀ r₀ a v) (hp' : regular_field_matrix_condition r₂ h_loc_21981 r₀' a' v')
    (hu : (r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.regular_function_pair_condition (a i, u') (c₀, u')) (hb' : ∀ u j, r.regular_function_pair_condition (u, a' j) (u, h_loc_21981)) :
    (r.N (norm_kronecker_eq_mul 0 fun _ => (r₀, r₀')) (norm_kronecker_eq_mul 0 (paired_coordinate_family c₀ h_loc_21981 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 a') v' -
        r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v * r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 a') v' := by
  obtain ⟨ρ⟩ := r.nonempty_monotone_subspace_pair
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (exists_independent_test_columns q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (norm_kronecker_eq_mul 0 fun _ => (r₀, r₀')) t q :=
    fun t q => relative_filtration_eq_weight ρ t _ q
  have hD := hm.norm_kronecker_eq_mul (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.norm_kronecker_eq_mul (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => h_loc_21981) 1
  have hB := hm.norm_kronecker_eq_mul (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.norm_kronecker_eq_mul (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => h_loc_21981) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := relative_rank_submodular ρ.M.toRelativeSubmoduleMeasure (test_columns_kronecker_one_1 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (regular_image_join_bound v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← independent_kronecker_columns, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine le_of_exp_mul_le_add (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v) *
        (Fintype.card μ' - r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 a') v')) fun c hc => ?_
    have h₁ : exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul c fun i => (a i.1, a' i.2)) ≤
        exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => map_monomial_1 _ (ρ.representation_identity ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (test_columns_kronecker_one_1 (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (independent_kronecker_columns (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := relative_rank_submodular ρ.M.toRelativeSubmoduleMeasure h₁ h₂
    have h₄ := (ρ.M.rel_monotone_left (independent_columns_scaling_bound (c₀ := c₀) (h_loc_21981 := h_loc_21981) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (relative_rank_submodular ρ.M.toRelativeSubmoduleMeasure bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (norm_kronecker_eq_mul 0 fun _ : μ => r₀) (Sum.elim (norm_kronecker_eq_mul c a) (norm_kronecker_eq_mul 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (norm_kronecker_eq_mul 0 fun _ : μ' => r₀') (Sum.elim (norm_kronecker_eq_mul c a') (norm_kronecker_eq_mul 0 fun _ : μ' => h_loc_21981)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (norm_kronecker_eq_mul 0 (fun _ => r₀) k.1).mul (norm_kronecker_eq_mul 0 (fun _ => r₀') k.2)) =
        norm_kronecker_eq_mul 0 fun _ => (r₀, r₀') := by funext k; simp [norm_kronecker_eq_mul, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, matrix_norm_shift hs _ _ _ c, matrix_norm_shift hs _ _ _ (c + c), matrix_norm_shift hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem negation_comp_kronecker (h : ℝ) (a : ι → C) : Tag.exi_106 ∘ norm_kronecker_eq_mul h a = norm_kronecker_eq_mul (-h) a := rfl

theorem pairing_transpose_swap (r : FinitelyGeneratedRelAlgClosedBase C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.flat_condition_transpose.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) m = r.N (norm_kronecker_eq_mul 0 a) (norm_kronecker_eq_mul 0 b) m.transpose := by
  rw [r.dual_norm_eq_transpose, negation_comp_kronecker, negation_comp_kronecker, neg_zero]

theorem regular_product_compatible.flat_condition_transpose (h : regular_product_compatible r₁ r₂ r) : regular_product_compatible r₁.flat_condition_transpose r₂.flat_condition_transpose r.flat_condition_transpose := fun b a m b' a' m' => by
  rw [r.dual_norm_eq_transpose, r₁.dual_norm_eq_transpose, r₂.dual_norm_eq_transpose, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.exi_106, Tag.mul, add_comm]

theorem regular_coordinate_relation.flat_condition_transpose {r : FinitelyGeneratedRelAlgClosedBase C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : regular_coordinate_relation r c₀ r₀ b v) :
    regular_field_matrix_condition r.flat_condition_transpose r₀ c₀ b v.transpose := fun c hc => by
  rw [pairing_transpose_swap, r.dual_norm_eq_transpose, Sum.comp_elim, negation_comp_kronecker, negation_comp_kronecker, negation_comp_kronecker, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem regular_pair_transpose {r : FinitelyGeneratedRelAlgClosedBase C R} {τ t₀ : R} (h : r.regular_parameter_condition τ t₀) : r.flat_condition_transpose.regular_function_pair_condition τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.exi_106 ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.exi_106 ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.dual_norm_eq_transpose, r.dual_norm_eq_transpose, e, e]
  exact h _ _ _ _

theorem matrix_scaling_comparison {c₀ : C} {r₀ : R} {h_loc_21981 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.MatrixNormScaling) (hm : regular_product_compatible r₁ r₂ r) (hp : regular_coordinate_relation r₁ c₀ r₀ b p)
    (hp' : regular_coordinate_relation r₂ h_loc_21981 r₀' b' p')
    (hu : (r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.regular_parameter_condition (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.regular_parameter_condition (τ, b' k) (τ, r₀')) :
    (r.N (norm_kronecker_eq_mul 0 (paired_coordinate_family r₀ r₀' b b' μ μ')) (norm_kronecker_eq_mul 0 fun _ => (c₀, h_loc_21981))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (norm_kronecker_eq_mul 0 b') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) p' -
        r₁.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) p * r₂.N (norm_kronecker_eq_mul 0 b') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) p' := by
  have h := regular_product_norm_comparison hs.flat_condition_transpose hm.flat_condition_transpose hp.flat_condition_transpose hp'.flat_condition_transpose (by rw [pairing_transpose_swap, Matrix.transpose_one, hu])
    (by rw [pairing_transpose_swap, Matrix.transpose_one, hu']) (fun k τ' => regular_pair_transpose (hb k τ')) fun τ k => regular_pair_transpose (hb' τ k)
  simpa only [pairing_transpose_swap, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end Ari_102.FiniteConfigurations.MatrixSpans
