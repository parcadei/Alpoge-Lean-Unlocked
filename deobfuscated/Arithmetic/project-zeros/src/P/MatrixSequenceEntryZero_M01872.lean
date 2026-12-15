module

public import P.IntegralLieMatrixRealization_M45919
public import P.SumAuxiliaryDigitsEq_M79521
public import P.ScaledMatrixProductExpansion_M73698
public import P.ConvolutionMemIff_M32082
public import P.OrderedFamilyIso_M16208
public import P.MemCoordinateProductIff_M17767
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

variable {A : DenseRationalPlaceSystem} {k : ℕ} (node : Fin k → ℤ)

def polynomial_block_subspace (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  assemble_coordinate_subspaces fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace PolynomialMatrix_3

open TaylorNodes

def sum_fin_prod_equiv {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def four_block_equiv (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def matrix_sequence_entry {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (scaled_matrix_product_expansion node n v p.1 p.2 : ℚ) • x p

theorem matrix_sequence_entry_zero {N : ℕ} (n : ℕ) (v : Fin k) : matrix_sequence_entry node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [matrix_sequence_entry]

theorem weighted_matrix_apply_eq_entry (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    arithmeticAction_1 W (cast_int_matrix ℚ (WeightedColumnData node b)) x (m, v) = matrix_sequence_entry node x m v := by
  rw [binary_map_apply_eq_sum]
  rfl

theorem shifted_matrix_sum_expansion {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    matrix_sequence_entry node x n v = matrix_sequence_entry node (x ∘ sum_fin_prod_equiv c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (scaled_matrix_product_expansion node n v (p.1 + c) p.2 : ℚ) • x (sum_fin_prod_equiv c s h (.inr p)) := by
  unfold matrix_sequence_entry
  rw [← (sum_fin_prod_equiv (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem block_matrix_sum_expansion (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    matrix_sequence_entry node x n v = matrix_sequence_entry node (x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (scaled_matrix_product_expansion node n v (p.1 + b) p.2 : ℚ) • x (four_block_equiv b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (scaled_matrix_product_expansion node n v (p.1 + 3 * b) p.2 : ℚ) • x (four_block_equiv b (.inr p)) := by
  unfold matrix_sequence_entry
  rw [← (four_block_equiv (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem shifted_matrix_sum {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (scaled_matrix_product_expansion node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (exists_denominator_dual_derivation_basis node s q v : ℚ) • matrix_sequence_entry node y (n - q) v := by
  simp_rw [matrix_coefficient_convolution node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold matrix_sequence_entry
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem shifted_matrix_sum_reindex {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (scaled_matrix_product_expansion node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (exists_denominator_dual_derivation_basis node s (s + q) v : ℚ) • matrix_sequence_entry node y (n - q) v := by
  simp_rw [scaled_matrix_product_convolution node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold matrix_sequence_entry
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem eq_zero_of_initial_entries_zero (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, matrix_sequence_entry node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (sum_fin_prod_equiv c s h).symm
  have hx : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (WeightedColumnData node b)) x = arithmeticAction_1 A.M.W (cast_int_matrix ℚ (WeightedColumnData node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [weighted_matrix_apply_eq_entry, shifted_matrix_sum_expansion node h, Pi.zero_apply]
    have hl : x ∘ sum_fin_prod_equiv c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (sum_fin_prod_equiv c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, matrix_sequence_entry_zero, zero_add]
    rw [shifted_matrix_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [dual_coefficient_eq_zero_of_lt node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := FiniteCoordinateOrbit.arithmetic_action_injective (weighted_column_mul_vec_injective node hinj b) hx
  funext p
  have := congrFun h0 (sum_fin_prod_equiv c s h (.inr p))
  simpa [x] using this

def polynomial_subspace (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem coefficient_step_eq_bot (z : A.M.F) {b m : ℕ} (h : m < b) : polynomial_subspace z b m = ⊥ := by
  simp [polynomial_subspace, h]

theorem coefficient_step_add (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : polynomial_subspace z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [polynomial_subspace, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem matrix_filtration_eq_top (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : polynomial_subspace z b m = ⊤ := by
  rw [polynomial_subspace, if_neg (by omega), if_neg (by omega)]

theorem matrix_filtration_generated (z : A.M.F) (hz : A.type_a_weight_parity_condition z) (b m : ℕ) : A.GeneratedSublattice (polynomial_subspace z b m) := by
  unfold polynomial_subspace
  split_ifs
  · exact generated_sublattice_bot_1
  · exact hz.2 _
  · exact generated_sublattice_top_1

theorem matrix_entry_mem_iff (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (assemble_coordinate_subspaces U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => matrix_sequence_entry node x m v) ∈ (U v m).1 := by
  unfold pull assemble_coordinate_subspaces
  simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_weighted_product_iff, HasComplexityBound.mem_coordinate_product_iff, weighted_matrix_apply_eq_entry]

def polynomial_span (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem mem_step_submodule_iff (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ polynomial_span z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem submodule_filtration_monotone (z : A.M.F) (b : ℕ) : Monotone (polynomial_span z b) := fun n n' h =>
  Submodule.comap_mono (int_102.Sub.le_iff_pointwise.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem matrix_sequence_mem_step (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (paired_block_subspace z b)).1 ↔ ∀ v, ∀ n < 2 * b, matrix_sequence_entry node y n v ∈ polynomial_span (z v) b n := by
  rw [show paired_block_subspace z b = assemble_coordinate_subspaces fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    matrix_entry_mem_iff]
  simp only [mem_step_submodule_iff]
  exact forall_congr' fun v => Fin.forall_iff

theorem matrix_sequence_mem_polynomial_step (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (polynomial_block_subspace z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => matrix_sequence_entry node x m v) ∈ (polynomial_subspace (z v) b m).1 := by
  rw [polynomial_block_subspace, matrix_entry_mem_iff]
  exact forall_congr' fun v => Fin.forall_iff

theorem initial_block_entry_eq (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    matrix_sequence_entry node x n v = matrix_sequence_entry node (x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (scaled_matrix_product_expansion node n v (p.1 + b) p.2 : ℚ) •
      x (four_block_equiv b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [scaled_expansion_eq_zero node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (scaled_matrix_product_expansion node n v (p.1 + 3 * b) p.2 : ℚ) • x (four_block_equiv b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [scaled_expansion_eq_zero node v _ (by omega), Int.cast_zero, zero_smul]
  rw [block_matrix_sum_expansion, hm, hh, add_zero, add_zero]

theorem shifted_entry_convolution (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    matrix_sequence_entry node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (exists_denominator_dual_derivation_basis node b (b + q) v : ℚ) • matrix_sequence_entry node (x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (scaled_matrix_product_expansion node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (four_block_equiv b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [scaled_expansion_eq_zero node v _ (by omega), Int.cast_zero, zero_smul]
  rw [block_matrix_sum_expansion, hL, matrix_sequence_entry_zero, hh, zero_add, add_zero]
  exact shifted_matrix_sum_reindex node (x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inr) n b v

theorem block_membership_iff (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (polynomial_block_subspace z b)).1 ↔
      x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (paired_block_subspace z b)).1 := by
  have hc : ∀ v, ((fun q => (exists_denominator_dual_derivation_basis node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using diagonal_basis_coeff_ne_zero node hinj v b
  rw [matrix_sequence_mem_polynomial_step, matrix_sequence_mem_step]
  constructor
  · intro hx
    have hei_109 : ∀ n < b, ∀ v, matrix_sequence_entry node (x ∘ four_block_equiv b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [coefficient_step_eq_bot _ hn, HasComplexityBound.mem_bot_of_empty_variables] at this
      rw [← initial_block_entry_eq node b x hn]
      exact congrFun this ()
    have hL := eq_zero_of_initial_entries_zero node hinj b b b (by ring) _ hei_109
    refine ⟨hL, fun v => ?_⟩
    refine (ConvolutionVanishing.convolution_mem_iff (polynomial_span (z v) b) (submodule_filtration_monotone (z v) b)
      (fun q => (exists_denominator_dual_derivation_basis node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [coefficient_step_add _ hn, shifted_entry_convolution node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [coefficient_step_eq_bot _ h1, HasComplexityBound.mem_bot_of_empty_variables, initial_block_entry_eq node b x h1, hL, matrix_sequence_entry_zero]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [coefficient_step_add _ (by omega), shifted_entry_convolution node b x hL (by omega)]
        exact (ConvolutionVanishing.convolution_mem_iff (polynomial_span (z v) b) (submodule_filtration_monotone (z v) b)
      (fun q => (exists_denominator_dual_derivation_basis node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [matrix_filtration_eq_top _ h2]
        exact Submodule.mem_top

theorem pull_double_block_eq (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (polynomial_block_subspace z b) =
      exists_perm_iff_constant_on_classes (four_block_equiv b) (is_big_o_finset_sum (is_big_o_finset_sum (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (paired_block_subspace z b))) ⊤) := by
  refine (FiniteCoordinateOrbit.reindex_eq_of_mem_iff _ fun x => ?_).symm
  rw [block_membership_iff node hinj, HasComplexityBound.mem_sum_submodule_iff, HasComplexityBound.mem_sum_submodule_iff, HasComplexityBound.mem_bot_of_empty_variables]
  simp only [int_102.Sub.top_carrier, Submodule.mem_top, and_true]
  rfl

theorem generated_sublattice_pull (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.type_a_weight_parity_condition (z v)) :
    A.GeneratedSublattice (pull node b (paired_block_subspace z b)) :=
  generated_sublattice_comap _ (generated_sublattice_weighted_product_1 fun v => generated_sublattice_product fun m => (hz v).2 _)

theorem sum_degree_polynomial_steps (d : SubspaceDegree A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (polynomial_subspace z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (polynomial_subspace z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (polynomial_subspace z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [coefficient_step_eq_bot _ (Finset.mem_range.mp hm), d.degree_bound_of_coordinates_mem]
  have h3 : ∑ m ∈ Finset.range b, d.deg (polynomial_subspace z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [matrix_filtration_eq_top _ (by omega), d.degree_top_1]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, coefficient_step_add _ (Finset.mem_range.mp hn)]

end PolynomialMatrix_3

open PolynomialMatrix_3 TaylorNodes

theorem pull_degree_identity (d : SubspaceDegree A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.type_a_weight_parity_condition (z v)) :
    d.deg (pull node (2 * b) (polynomial_block_subspace z b)) = d.deg (pull node b (paired_block_subspace z b)) ∧
      d.deg (polynomial_block_subspace z b) = d.deg (paired_block_subspace z b) := by
  constructor
  · have hΓ := generated_sublattice_pull node b hz
    rw [pull_double_block_eq node hinj, d.reindex _ _ (generated_sublattice_combine (generated_sublattice_combine generated_sublattice_bot_1 hΓ) generated_sublattice_top_1),
      d.sum_index_submodule _ _ (generated_sublattice_combine generated_sublattice_bot_1 hΓ) generated_sublattice_top_1, d.sum_index_submodule _ _ generated_sublattice_bot_1 hΓ, d.degree_bound_of_coordinates_mem, d.degree_top_1,
      zero_add, add_zero]
  · have hV : paired_block_subspace z b = assemble_coordinate_subspaces fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : polynomial_block_subspace z b = assemble_coordinate_subspaces fun v (m : Fin (2 * (2 * b))) => polynomial_subspace (z v) b m := rfl
    rw [hD, hV, assemble_coordinate_subspaces, assemble_coordinate_subspaces,
      d.degree_product_eq_sum fun v => generated_sublattice_product fun (m : Fin (2 * (2 * b))) => matrix_filtration_generated (z v) (hz v) b m,
      d.degree_product_eq_sum fun v => generated_sublattice_product fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.sum_transform_degree fun (m : Fin (2 * (2 * b))) => matrix_filtration_generated (z v) (hz v) b m,
      d.sum_transform_degree fun (m : Fin (2 * b)) => (hz v).2 _]
    exact sum_degree_polynomial_steps d b (z v)

theorem degree_two_coordinate_flag_zero (d : SubspaceDegree A) (hinj : Function.Injective node) :
    subspace_weight node d 1 (assemble_coordinate_subspaces fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.GeneratedSublattice (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact generated_sublattice_bot_1
    · exact generated_sublattice_top_1
  have exists_weighted_homogeneous_monic_relation : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.degree_bound_of_coordinates_mem
    · exact d.degree_top_1
  have h1 : d.deg (assemble_coordinate_subspaces fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [assemble_coordinate_subspaces, d.degree_product_eq_sum fun v => generated_sublattice_product hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.sum_transform_degree hw]
      exact Finset.sum_eq_zero fun m _ => exists_weighted_homogeneous_monic_relation m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      matrix_sequence_entry node x 0 v = matrix_sequence_entry node (x ∘ sum_fin_prod_equiv 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [shifted_matrix_sum_expansion node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [scaled_expansion_eq_zero node v _ (by omega), Int.cast_zero, zero_smul]
  have positive_matrix_family_data : pull node 1 (assemble_coordinate_subspaces fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      exists_perm_iff_constant_on_classes (sum_fin_prod_equiv 1 1 rfl) (is_big_o_finset_sum (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (FiniteCoordinateOrbit.reindex_eq_of_mem_iff _ fun x => ?_).symm
    rw [matrix_entry_mem_iff, HasComplexityBound.mem_sum_submodule_iff, HasComplexityBound.mem_bot_of_empty_variables]
    simp only [int_102.Sub.top_carrier, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, HasComplexityBound.mem_bot_of_empty_variables, hm, hsplit]
        change (fun _ : Unit => matrix_sequence_entry node ((fun i => x (sum_fin_prod_equiv 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, matrix_sequence_entry_zero]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine eq_zero_of_initial_entries_zero node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, HasComplexityBound.mem_bot_of_empty_variables] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [subspace_weight, h1, positive_matrix_family_data, d.reindex _ _ (generated_sublattice_combine generated_sublattice_bot_1 generated_sublattice_top_1), d.sum_index_submodule _ _ generated_sublattice_bot_1 generated_sublattice_top_1,
    d.degree_bound_of_coordinates_mem, d.degree_top_1]
  norm_num

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
