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

theorem relative_rank_submodular (M : RelativeSubmoduleMeasure.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toint_102.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_right_1 X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.rel_sup_right_1, M.rel_sup_right_1]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.rel_triangle_1 _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.rel_sup_right_1, ← M.rel_sup_right_1 (X ⊔ Y), ← M.rel_sup_right_1 X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.rel_antitone_right_1 _ (sup_le hY le_sup_right)

theorem le_of_exp_mul_le_add {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v height_cons_one_le_sum, le_abs_self c]

variable {C R C' R' : Type}

def regular_product_compatible (r₁ : FinitelyGeneratedRelAlgClosedBase C R) (r₂ : FinitelyGeneratedRelAlgClosedBase C' R') (r : FinitelyGeneratedRelAlgClosedBase (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def regular_field_matrix_condition (r : FinitelyGeneratedRelAlgClosedBase C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (Sum.elim (norm_kronecker_eq_mul c a) (norm_kronecker_eq_mul 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v + Fintype.card μ

def regular_coordinate_relation (r : FinitelyGeneratedRelAlgClosedBase C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (norm_kronecker_eq_mul (-c) b) (norm_kronecker_eq_mul 0 fun _ : μ => r₀)) (norm_kronecker_eq_mul 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : FinitelyGeneratedRelAlgClosedBase C R} {r₂ : FinitelyGeneratedRelAlgClosedBase C' R'} {r : FinitelyGeneratedRelAlgClosedBase (C × C') (R × R')}

theorem regular_product_compatible.norm_kronecker_eq_mul (h : regular_product_compatible r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (norm_kronecker_eq_mul 0 fun k : κ × κ' => (b k.1, b' k.2)) (norm_kronecker_eq_mul 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) m * r₂.N (norm_kronecker_eq_mul 0 b') (norm_kronecker_eq_mul 0 a') m' := by
  have e := h (MatrixSpans.norm_kronecker_eq_mul 0 b) (MatrixSpans.norm_kronecker_eq_mul 0 a) m (MatrixSpans.norm_kronecker_eq_mul 0 b')
    (MatrixSpans.norm_kronecker_eq_mul 0 a') m'
  simp only [Tag.mul, MatrixSpans.norm_kronecker_eq_mul, add_zero] at e
  exact_mod_cast e

theorem matrix_norm_shift {r : FinitelyGeneratedRelAlgClosedBase C R} (hs : r.MatrixNormScaling) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (norm_kronecker_eq_mul c a) m : ℝ) = Real.exp c * r.N b (norm_kronecker_eq_mul 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [norm_kronecker_eq_mul, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {h_loc_21981 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : MonotoneSubspacePair r)

omit [DecidableEq μ] in
theorem test_columns_kronecker_one_1 (hb' : ∀ u j, r.regular_function_pair_condition (u, a' j) (u, h_loc_21981)) (h : ℝ) (k₀ : Tag (R × R')) :
    exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, a' i.2)) ≤
      exists_independent_test_columns (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, h_loc_21981)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine test_columns_le_of_span _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra eva_108; simp [eva_108] at hj
    exact tagged_subspace_le_sup ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem regular_image_join_bound (hb : ∀ i u', r.regular_function_pair_condition (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, a' i.2)) ≤
      exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine test_columns_le_of_span _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra eva_108; simp [eva_108] at hj
    exact tagged_subspace_le_sup ρ (hb _ _) h k₀

def paired_coordinate_family (c₀ : C) (h_loc_21981 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, h_loc_21981)) fun i => (c₀, a' i.2)

theorem independent_kronecker_columns (h : ℝ) :
    exists_independent_test_columns (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ norm_kronecker_eq_mul h (paired_coordinate_family c₀ h_loc_21981 a a' μ μ')) =
      exists_independent_test_columns (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ norm_kronecker_eq_mul h fun i => (a i.1, h_loc_21981)) ⊔
        exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul h fun i => (c₀, a' i.2)) := by
  rw [← test_columns_append_eq_sup]
  congr 1
  funext x
  cases x <;> rfl

theorem independent_columns_scaling_bound (h : ℝ) :
    exists_independent_test_columns (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (norm_kronecker_eq_mul h a) (norm_kronecker_eq_mul 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (norm_kronecker_eq_mul h a') (norm_kronecker_eq_mul 0 fun _ : μ' => h_loc_21981) i.2)) ≤
      (exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul (h + h) fun i => (a i.1, a' i.2)) ⊔
        exists_independent_test_columns (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ norm_kronecker_eq_mul h (paired_coordinate_family c₀ h_loc_21981 a a' μ μ'))) ⊔
        exists_independent_test_columns ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ norm_kronecker_eq_mul 0 fun _ => (c₀, h_loc_21981)) := by
  refine test_columns_le ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert column_image_le_matrix_image _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert column_image_le_matrix_image _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert column_image_le_matrix_image _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert column_image_le_matrix_image _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, norm_kronecker_eq_mul, paired_coordinate_family, Matrix.kroneckerMap_apply]

variable {v v'}
theorem regular_product_norm_comparison (hs : r.MatrixNormScaling) (hm : regular_product_compatible r₁ r₂ r) (hp : regular_field_matrix_condition r₁ c₀ r₀ a v)
    (hp' : regular_field_matrix_condition r₂ h_loc_21981 r₀' a' v')
    (hu : (r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.regular_function_pair_condition (a i, u') (c₀, u')) (hb' : ∀ u j, r.regular_function_pair_condition (u, a' j) (u, h_loc_21981)) :
    (r.N (norm_kronecker_eq_mul 0 fun _ => (r₀, r₀')) (norm_kronecker_eq_mul 0 (paired_coordinate_family c₀ h_loc_21981 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 a') v' -
        r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v * r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 a') v' := by
  obtain ⟨ρ⟩ := FilteredMatrixGauge.nonempty_monotone_subspace_pair r
  have hk : (norm_kronecker_eq_mul 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.norm_kronecker_eq_mul (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (norm_kronecker_eq_mul 0 fun _ => (r₀, r₀')) (norm_kronecker_eq_mul c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) v * r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 a') v') :=
    fun c => by rw [matrix_norm_shift hs, hP]
  have hA := hm.norm_kronecker_eq_mul (fun _ => r₀) a v (fun _ => r₀') (fun _ => h_loc_21981) (1 : Matrix μ' μ' ℚ)
  have hB := hm.norm_kronecker_eq_mul (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.norm_kronecker_eq_mul (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => h_loc_21981)
    (1 : Matrix μ' μ' ℚ)
  have blo_104 := matrix_norm_shift hs (norm_kronecker_eq_mul 0 fun _ => (r₀, r₀')) (paired_coordinate_family c₀ h_loc_21981 a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := relative_rank_submodular ρ.M.toRelativeSubmoduleMeasure (test_columns_kronecker_one_1 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (regular_image_join_bound v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← independent_kronecker_columns] at h1
  simp only [relative_filtration_eq_weight, ← hk] at h1
  norm_cast at h1
  have h_loc_21736 := NNReal.coe_le_coe.mpr h1
  push_cast at h_loc_21736
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at h_loc_21736; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => le_of_exp_mul_le_add (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      norm_kronecker_eq_mul c (fun i => (a i.1, a' i.2)) i ≤ norm_kronecker_eq_mul (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have h_loc_11117 : exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul c fun i => (a i.1, a' i.2)) ≤
      exists_independent_test_columns (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (test_columns_le fun i =>
      (gradient_estimate_mono _ (ρ.representation_identity (hle i))).trans
        (column_image_le_matrix_image (v ⊗ₖ v') (ρ.U ∘ norm_kronecker_eq_mul (c + c) fun i => (a i.1, a' i.2)) i))
  have h_le_5853 := (test_columns_kronecker_one_1 v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (independent_kronecker_columns (c₀ := c₀) (h_loc_21981 := h_loc_21981) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.rel_monotone_left (independent_columns_scaling_bound (c₀ := c₀) (h_loc_21981 := h_loc_21981) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (relative_rank_submodular ρ.M.toRelativeSubmoduleMeasure (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (relative_rank_submodular ρ.M.toRelativeSubmoduleMeasure h_loc_11117 h_le_5853)
  simp only [relative_filtration_eq_weight, ← hk] at h4
  norm_cast at h4
  have h_loc_2751 := NNReal.coe_le_coe.mpr h4
  push_cast at h_loc_2751
  have e := hm (norm_kronecker_eq_mul 0 fun _ : μ => r₀) (Sum.elim (norm_kronecker_eq_mul c a) (norm_kronecker_eq_mul 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (norm_kronecker_eq_mul 0 fun _ : μ' => r₀') (Sum.elim (norm_kronecker_eq_mul c a') (norm_kronecker_eq_mul 0 fun _ : μ' => h_loc_21981))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (norm_kronecker_eq_mul 0 (fun _ => r₀) k.1).mul (norm_kronecker_eq_mul 0 (fun _ => r₀') k.2)) =
    norm_kronecker_eq_mul 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, norm_kronecker_eq_mul]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, blo_104, hM, Real.exp_add] at h_loc_2751
  nlinarith [h_loc_2751]
end join

omit [Fintype ι] in
theorem negation_comp_kronecker (h : ℝ) (a : ι → C) : Tag.exi_106 ∘ norm_kronecker_eq_mul h a = norm_kronecker_eq_mul (-h) a := rfl

theorem pairing_transpose_swap (r : FinitelyGeneratedRelAlgClosedBase C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.flat_condition_transpose.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) m = r.N (norm_kronecker_eq_mul 0 a) (norm_kronecker_eq_mul 0 b) m.transpose := by
  rw [FilteredMatrixGauge.dual_norm_eq_transpose, negation_comp_kronecker, negation_comp_kronecker, neg_zero]

theorem regular_product_compatible.flat_condition_transpose (h : regular_product_compatible r₁ r₂ r) : regular_product_compatible r₁.flat_condition_transpose r₂.flat_condition_transpose r.flat_condition_transpose := by
  unfold regular_product_compatible
  intros
  simp only [FilteredMatrixGauge.dual_norm_eq_transpose, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.exi_106, Tag.mul, add_comm]

theorem regular_coordinate_relation.flat_condition_transpose {r : FinitelyGeneratedRelAlgClosedBase C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : regular_coordinate_relation r c₀ r₀ b v) : regular_field_matrix_condition r.flat_condition_transpose r₀ c₀ b v.transpose := by
  intro c hc
  simpa [FilteredMatrixGauge.dual_norm_eq_transpose, Matrix.transpose_fromCols, Sum.comp_elim, negation_comp_kronecker] using h c hc

theorem regular_pair_transpose {r : FinitelyGeneratedRelAlgClosedBase C R} {τ t₀ : R} (h : r.regular_parameter_condition τ t₀) : r.flat_condition_transpose.regular_function_pair_condition τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [FilteredMatrixGauge.dual_norm_eq_transpose]
  convert h (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem matrix_scaling_comparison {c₀ : C} {r₀ : R} {h_loc_21981 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.MatrixNormScaling) (hm : regular_product_compatible r₁ r₂ r)
    (hp : regular_coordinate_relation r₁ c₀ r₀ b p) (hp' : regular_coordinate_relation r₂ h_loc_21981 r₀' b' p')
    (hu : (r₁.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (norm_kronecker_eq_mul 0 fun _ => r₀') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.regular_parameter_condition (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.regular_parameter_condition (τ, b' k) (τ, r₀')) :
    (r.N (norm_kronecker_eq_mul 0 (paired_coordinate_family r₀ r₀' b b' μ μ')) (norm_kronecker_eq_mul 0 fun _ => (c₀, h_loc_21981))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (norm_kronecker_eq_mul 0 b') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) p' -
        r₁.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) p * r₂.N (norm_kronecker_eq_mul 0 b') (norm_kronecker_eq_mul 0 fun _ => h_loc_21981) p' := by
  have e := regular_product_norm_comparison (v := p.transpose) (v' := p'.transpose) hs.flat_condition_transpose hm.flat_condition_transpose hp.flat_condition_transpose hp'.flat_condition_transpose
    (by rw [pairing_transpose_swap, Matrix.transpose_one, hu]) (by rw [pairing_transpose_swap, Matrix.transpose_one, hu'])
    (regular_pair_transpose <| hb · ·) (regular_pair_transpose <| hb' · ·)
  simpa [pairing_transpose_swap, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end Ari_102.FiniteConfigurations.MatrixSpans
