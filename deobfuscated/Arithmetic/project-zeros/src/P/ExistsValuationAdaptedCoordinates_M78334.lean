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

theorem le_of_triangular_mul_ne_zero {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem le_of_identity_entry_ne_zero [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem FiniteMatrixPresentation.triangular_presentation_refl (τ : FiniteMatrixPresentation C R) : ∃ f g, τ.TriangularPresentationMap τ f g := by
  classical
  exact ⟨1, 1, le_of_identity_entry_ne_zero, le_of_identity_entry_ne_zero, vecMul_one _, by simp⟩

theorem FiniteMatrixPresentation.triangular_presentation_trans (τ τ' τ'' : FiniteMatrixPresentation C R) (h : ∃ f g, τ.TriangularPresentationMap τ' f g)
    (h' : ∃ f g, τ'.TriangularPresentationMap τ'' f g) : ∃ f g, τ.TriangularPresentationMap τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, le_of_triangular_mul_ne_zero b.col a.col, le_of_triangular_mul_ne_zero b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (FiniteMatrixPresentation C R) where
  le τ τ' := ∃ f g, τ.TriangularPresentationMap τ' f g
  le_refl := FiniteMatrixPresentation.triangular_presentation_refl
  le_trans := FiniteMatrixPresentation.triangular_presentation_trans

theorem FiniteMatrixPresentation.triangular_presentation_to_unit (τ : FiniteMatrixPresentation C R) : ∃ f g, τ.TriangularPresentationMap ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (FiniteMatrixPresentation C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := FiniteMatrixPresentation.triangular_presentation_to_unit

variable (r : FilteredMatrixGauge C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def estimate_of_single_depth_weight (τ : ι → FiniteMatrixPresentation C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def differential_elimination_bound (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def exists_valuation_adapted_coordinates (τ : ι → FiniteMatrixPresentation C R) : ℝ≥0 := r.N Prod.snd Prod.snd (estimate_of_single_depth_weight τ)
def relation_height_data (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ t))

theorem adapted_coordinate_bound_le_height (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : exists_valuation_adapted_coordinates r τ ≤ relation_height_data r τ t :=
  matrix_value_le_from_rows r _ _ _ _ _

theorem relation_height_zero_le (τ : ι → FiniteMatrixPresentation C R) : relation_height_data r τ (0 : Matrix κ ι ℚ) ≤ exists_valuation_adapted_coordinates r τ := by
  classical
  have e : fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * estimate_of_single_depth_weight τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [differential_elimination_bound]
  rw [relation_height_data, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem relation_height_mul_le (τ : ι → FiniteMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    relation_height_data r τ (s * t) ≤ relation_height_data r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, differential_elimination_bound, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [relation_height_data, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem adapted_value_le_add_relation_height (σ : κ → FiniteMatrixPresentation C R) (τ : ι → FiniteMatrixPresentation C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    relation_height_data r τ (s * t) + exists_valuation_adapted_coordinates r σ ≤ exists_valuation_adapted_coordinates r τ + relation_height_data r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).TriangularPresentationMap (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : differential_elimination_bound σ s * F = differential_elimination_bound τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [differential_elimination_bound, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : estimate_of_single_depth_weight σ * F = G * estimate_of_single_depth_weight τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [estimate_of_single_depth_weight, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [relation_height_data, relation_height_data, exists_valuation_adapted_coordinates, exists_valuation_adapted_coordinates, ← hout]
  refine matrix_relation_of_intertwining r Prod.snd (differential_elimination_bound σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem depth_weight_sum_prod_distrib (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    estimate_of_single_depth_weight (Sum.elim τ τ') x y =
      fromBlocks (estimate_of_single_depth_weight τ) 0 0 (estimate_of_single_depth_weight τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [estimate_of_single_depth_weight] <;>
    split_ifs <;> simp_all

theorem valuation_coordinates_add (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) :
    exists_valuation_adapted_coordinates r (Sum.elim τ τ') = exists_valuation_adapted_coordinates r τ + exists_valuation_adapted_coordinates r τ' := by
  refine (reindex_coordinate_data r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (depth_weight_sum_prod_distrib τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem upper_block_rank_formula (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : relation_height_data r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (estimate_of_single_depth_weight τ) (differential_elimination_bound τ t))
          (fromRows 0 (differential_elimination_bound τ' w)) 0 (fromRows (estimate_of_single_depth_weight τ') (differential_elimination_bound τ' t'))) := by
  refine reindex_coordinate_data r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [estimate_of_single_depth_weight, differential_elimination_bound] <;> split_ifs <;> simp_all

theorem relation_height_pair_bounds (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    relation_height_data r (Sum.elim τ τ') (fromBlocks t 0 0 t') = relation_height_data r τ t + relation_height_data r τ' t' ∧
      relation_height_data r τ t + relation_height_data r τ' t' ≤ relation_height_data r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (differential_elimination_bound τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [differential_elimination_bound]
  rw [upper_block_rank_formula, upper_block_rank_formula, h0]
  exact r.block _ _ _ _ _ _ _

def sum_nat_abs_coeff_le (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 := relation_height_data r τ t - exists_valuation_adapted_coordinates r τ

theorem relation_height_sub_eq (τ : ι → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ) :
    (sum_nat_abs_coeff_le r τ t : ℝ) = relation_height_data r τ t - exists_valuation_adapted_coordinates r τ :=
  NNReal.coe_sub (adapted_coordinate_bound_le_height r τ t)

theorem coefficient_sum_zero_matrix (τ : ι → FiniteMatrixPresentation C R) : sum_nat_abs_coeff_le r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (relation_height_zero_le r τ)

theorem product_coordinate_bounds (σ : κ → FiniteMatrixPresentation C R) (τ : ι → FiniteMatrixPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    sum_nat_abs_coeff_le r τ (s * t) ≤ sum_nat_abs_coeff_le r σ s ∧ sum_nat_abs_coeff_le r τ (s * t) ≤ sum_nat_abs_coeff_le r τ t := by
  have h1 := NNReal.coe_le_coe.2 (adapted_value_le_add_relation_height r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (relation_height_mul_le r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [relation_height_sub_eq, relation_height_sub_eq] <;> linarith

theorem coefficient_sum_pair_bounds (τ : ι → FiniteMatrixPresentation C R) (τ' : ι' → FiniteMatrixPresentation C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    sum_nat_abs_coeff_le r (Sum.elim τ τ') (fromBlocks t 0 0 t') = sum_nat_abs_coeff_le r τ t + sum_nat_abs_coeff_le r τ' t' ∧
      sum_nat_abs_coeff_le r τ t + sum_nat_abs_coeff_le r τ' t' ≤ sum_nat_abs_coeff_le r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := relation_height_pair_bounds r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (valuation_coordinates_add r τ τ')
  have h_loc_21736 := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb h_loc_21736 h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, relation_height_sub_eq] <;> linarith

def eq_zero_of_pos_def_sylvester : FilteredMatrixRank_1 ℚ (FiniteMatrixPresentation C R) where
  rk _ τ t := sum_nat_abs_coeff_le r τ t
  erank_eq_zero_iff_algebraic _ τ := coefficient_sum_zero_matrix r τ
  rank_mul_le_3 _ σ τ s t _ h := product_coordinate_bounds r σ τ s t h
  matrix_family_compatibility_1 _ _ τ τ' t t' w _ _ _ := coefficient_sum_pair_bounds r τ τ' t t' w

end Ari_102.FiniteConfigurations.MatrixFamily
