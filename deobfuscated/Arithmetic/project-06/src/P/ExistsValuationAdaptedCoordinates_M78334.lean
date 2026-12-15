module

public import P.MatrixMeasureMulLe_M93892

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixFamily

structure FiniteMatrixPresentation (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure FiniteMatrixPresentation.TriangularPresentationMap (τ τ' : FiniteMatrixPresentation C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem le_of_triangular_mul_ne_zero {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem le_of_identity_entry_ne_zero [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem FiniteMatrixPresentation.triangular_presentation_refl (τ : FiniteMatrixPresentation C R) : ∃ f g, τ.TriangularPresentationMap τ f g := by
  classical
  exact ⟨1, 1, le_of_identity_entry_ne_zero, le_of_identity_entry_ne_zero, vecMul_one _, by simp⟩

theorem FiniteMatrixPresentation.triangular_presentation_trans (τ τ' τ'' : FiniteMatrixPresentation C R) (h : ∃ f g, τ.TriangularPresentationMap τ' f g) (h' : ∃ f g, τ'.TriangularPresentationMap τ'' f g) :
    ∃ f g, τ.TriangularPresentationMap τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, le_of_triangular_mul_ne_zero h'.col h.col, le_of_triangular_mul_ne_zero h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (FiniteMatrixPresentation C R) where
  le τ τ' := ∃ f g, τ.TriangularPresentationMap τ' f g
  le_refl := FiniteMatrixPresentation.triangular_presentation_refl
  le_trans := FiniteMatrixPresentation.triangular_presentation_trans

theorem FiniteMatrixPresentation.triangular_presentation_to_unit (τ : FiniteMatrixPresentation C R) : ∃ f g, τ.TriangularPresentationMap ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (FiniteMatrixPresentation C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := FiniteMatrixPresentation.triangular_presentation_to_unit

variable (r : FilteredMatrixGauge C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def estimate_of_single_depth_weight (τ : ι → FiniteMatrixPresentation C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def differential_elimination_bound (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def exists_valuation_adapted_coordinates (τ : ι → FiniteMatrixPresentation C R) : ℝ≥0 := r.N Prod.snd Prod.snd (estimate_of_single_depth_weight τ)
def relation_height_data (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ t))

theorem adapted_coordinate_bound_le_height (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : exists_valuation_adapted_coordinates r τ ≤ relation_height_data r τ t := matrix_value_le_from_rows r _ _ _ _ _

theorem relation_height_zero_le (τ : ι → FiniteMatrixPresentation C R) : relation_height_data r τ (0 : Matrix κ ι ℚ) ≤ exists_valuation_adapted_coordinates r τ := by
  classical
  refine mat_101 r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [differential_elimination_bound]

theorem relation_height_mul_le (τ : ι → FiniteMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : relation_height_data r τ (s * t) ≤ relation_height_data r τ t := by
  classical
  refine mat_101 r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [differential_elimination_bound, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem adapted_value_le_add_relation_height (σ : κ → FiniteMatrixPresentation C R) (τ : ι → FiniteMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : relation_height_data r τ (s * t) + exists_valuation_adapted_coordinates r σ ≤ exists_valuation_adapted_coordinates r τ + relation_height_data r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).TriangularPresentationMap (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : differential_elimination_bound σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = differential_elimination_bound τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [differential_elimination_bound, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold relation_height_data exists_valuation_adapted_coordinates
  rw [← hout]
  refine matrix_relation_of_intertwining r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [estimate_of_single_depth_weight, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [estimate_of_single_depth_weight, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem depth_weight_sum_prod_distrib (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    estimate_of_single_depth_weight (Sum.elim τ τ') x y =
      fromBlocks (estimate_of_single_depth_weight τ) 0 0 (estimate_of_single_depth_weight τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [estimate_of_single_depth_weight, h]
  · simp [estimate_of_single_depth_weight]
  · simp [estimate_of_single_depth_weight]
  · by_cases h : k = i <;> simp [estimate_of_single_depth_weight, h]

theorem valuation_coordinates_add (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) : exists_valuation_adapted_coordinates r (Sum.elim τ τ') = exists_valuation_adapted_coordinates r τ + exists_valuation_adapted_coordinates r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine reindex_coordinate_data r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact depth_weight_sum_prod_distrib τ τ'

theorem upper_block_rank_formula (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : relation_height_data r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ t)) (fromRows 0 (differential_elimination_bound τ' w)) 0 (fromRows (estimate_of_single_depth_weight τ') (differential_elimination_bound τ' t'))) := by
  refine reindex_coordinate_data r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [depth_weight_sum_prod_distrib, differential_elimination_bound]

theorem relation_height_pair_bounds (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : relation_height_data r (Sum.elim τ τ') (fromBlocks t 0 0 t') = relation_height_data r τ t + relation_height_data r τ' t' ∧
      relation_height_data r τ t + relation_height_data r τ' t' ≤ relation_height_data r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (differential_elimination_bound τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [differential_elimination_bound]
  rw [upper_block_rank_formula, upper_block_rank_formula, h0]
  exact r.block _ _ _ _ _ _ _

def sum_nat_abs_coeff_le (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 := relation_height_data r τ t - exists_valuation_adapted_coordinates r τ

theorem relation_height_sub_eq (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : (sum_nat_abs_coeff_le r τ t : ℝ) = relation_height_data r τ t - exists_valuation_adapted_coordinates r τ :=
  NNReal.coe_sub (adapted_coordinate_bound_le_height r τ t)

theorem coefficient_sum_zero_matrix (τ : ι → FiniteMatrixPresentation C R) : sum_nat_abs_coeff_le r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (relation_height_zero_le r τ)

theorem product_coordinate_bounds (σ : κ → FiniteMatrixPresentation C R) (τ : ι → FiniteMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : sum_nat_abs_coeff_le r τ (s * t) ≤ sum_nat_abs_coeff_le r σ s ∧ sum_nat_abs_coeff_le r τ (s * t) ≤ sum_nat_abs_coeff_le r τ t := by
  refine ⟨?_, tsub_le_tsub_right (relation_height_mul_le r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (adapted_value_le_add_relation_height r σ τ s t h)
  rw [← NNReal.coe_le_coe, relation_height_sub_eq, relation_height_sub_eq]
  push_cast at this
  linarith

theorem coefficient_sum_pair_bounds (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : sum_nat_abs_coeff_le r (Sum.elim τ τ') (fromBlocks t 0 0 t') = sum_nat_abs_coeff_le r τ t + sum_nat_abs_coeff_le r τ' t' ∧
      sum_nat_abs_coeff_le r τ t + sum_nat_abs_coeff_le r τ' t' ≤ sum_nat_abs_coeff_le r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := relation_height_pair_bounds r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, relation_height_sub_eq, valuation_coordinates_add, h₁] at h₃ ⊢
  constructor <;> linarith

def eq_zero_of_pos_def_sylvester : FilteredMatrixRank_1 ℚ (FiniteMatrixPresentation C R) where
  rk _ τ t := sum_nat_abs_coeff_le r τ t
  erank_eq_zero_iff_algebraic _ τ := coefficient_sum_zero_matrix r τ
  rank_mul_le_3 _ σ τ s t _ h := product_coordinate_bounds r σ τ s t h
  matrix_family_compatibility_1 _ _ τ τ' t t' w _ _ _ := coefficient_sum_pair_bounds r τ τ' t t' w

end Ari_102.FiniteConfigurations.MatrixFamily
