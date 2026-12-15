module
public import P.AlgebraicIndependentOfAdjoinEqTop_M23431
public import P.ExistsUniformAuxiliaryParameters_M56691

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixWeights
open DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem matrix_height_smul {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : integer_matrix_height (q • g) = integer_matrix_height g := by
  simp only [integer_matrix_height, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem matrix_height_reindex_rows (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : integer_matrix_height (g.submatrix f id) = integer_matrix_height g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem integer_matrix_height_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    integer_matrix_height (Matrix.fromRows g g') = integer_matrix_height g + integer_matrix_height g' := by
  simp only [integer_matrix_height, Fintype.sum_sum_type]
  rfl

private theorem card_filter_eq_of_equiv {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem card_filter_eq_of_bijective {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem matrix_height_block_diagonal (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    integer_matrix_height (Matrix.fromBlocks g 0 0 g') = integer_matrix_height g + integer_matrix_height g' := by
  simp only [integer_matrix_height, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (card_filter_eq_of_equiv (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (card_filter_eq_of_bijective (fun i => by simp) (fun i => by exact Iff.rfl))

theorem matrix_height_one [DecidableEq ι] : integer_matrix_height (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [integer_matrix_height, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem one_mul_vec_injective [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem injective_mul_vec_reindex_rows {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

structure FiniteIndexData (A : DenseRationalPlaceSystem) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [integrable_point_shift_base : Fintype κ₁]
  [integrable_base_shift_point : Fintype κ₂]
  S : A.M.Sub ι
  word : A.GeneratedSublattice S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] FiniteIndexData.fin FiniteIndexData.integrable_point_shift_base FiniteIndexData.integrable_base_shift_point

namespace FiniteIndexData
variable (p p' : FiniteIndexData A)

theorem auxiliary_space_generated : A.GeneratedSublattice (prime_degree_bounds_map_cast_int_matrix p.g p.S) := generated_sublattice_map_2 _ p.word
def orbit_matrix_kernel : OrderedFamilyIso A := exists_multiple_of_eigenvalue_mem p.S p.word
def ordered_family_iso : OrderedFamilyIso A :=
  exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p.g p.S)) (generated_sublattice_map_2 _ p.auxiliary_space_generated) + exists_multiple_of_eigenvalue_mem (flat (prime_degree_bounds_map_cast_int_matrix p.g p.S)) (generated_sublattice_comap _ p.auxiliary_space_generated)
def val : ℝ := A.local_component_lifting p.g p.S + A.local_component_lifting (left_projection_matrix p.κ₁ p.κ₂) (prime_degree_bounds_map_cast_int_matrix p.g p.S) - Fin_101.eta_100 p.S * Real.log p.R - integer_matrix_height p.g

def eval_weighted_homogeneous_scale (q : ℕ) (hq : 1 ≤ q) : FiniteIndexData A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem flat_value_add {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : prime_degree_bounds_map_cast_int_matrix p.g p.S = X) (h : A.GeneratedSublattice X) :
    p.ordered_family_iso = exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate X) (generated_sublattice_map_2 _ h) + exists_multiple_of_eigenvalue_mem (flat X) (generated_sublattice_comap _ h) := by
  subst e; rfl

theorem weighted_scale_matrix (q : ℕ) (hq : 1 ≤ q) : (p.eval_weighted_homogeneous_scale q hq).ordered_family_iso = p.ordered_family_iso :=
  ((p.eval_weighted_homogeneous_scale q hq).flat_value_add (auxiliary_space_smul (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.auxiliary_space_generated).trans rfl

theorem scaled_coordinate_mem_and_valuation (q : ℕ) (hq : 1 ≤ q) : (p.eval_weighted_homogeneous_scale q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.local_component_lifting ((q : ℤ) • p.g) p.S + A.local_component_lifting (left_projection_matrix p.κ₁ p.κ₂) (prime_degree_bounds_map_cast_int_matrix ((q : ℤ) • p.g) p.S) -
      Fin_101.eta_100 p.S * Real.log ((q * p.R : ℕ) : ℝ) - integer_matrix_height ((q : ℤ) • p.g) = p.val
  rw [local_lift_scale hq p.inj p.word, auxiliary_space_smul (show (q : ℤ) ≠ 0 by omega), matrix_height_smul (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev exists_complementary_rank_minor : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem injective_block_submatrix_mul_vec : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.exists_complementary_rank_minor p').symm id).mulVec := by
  intro x y h
  have h₁ := injective_mul_vec_reindex_rows (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.exists_complementary_rank_minor p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : FiniteIndexData A where
  S := is_big_o_finset_sum p.S p'.S
  word := generated_sublattice_combine p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.exists_complementary_rank_minor p').symm id
  inj := p.injective_block_submatrix_mul_vec p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.exists_complementary_rank_minor p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem auxiliary_space_sum_bound (h : p'.R = p.R) :
    prime_degree_bounds_map_cast_int_matrix (p.add p' h).g (p.add p' h).S = exists_perm_iff_constant_on_classes (p.exists_complementary_rank_minor p') (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix p.g p.S) (prime_degree_bounds_map_cast_int_matrix p'.g p'.S)) := by
  show prime_degree_bounds_map_cast_int_matrix ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.exists_complementary_rank_minor p').symm id) (is_big_o_finset_sum p.S p'.S) = _
  rw [auxiliary_space_reindex, auxiliary_space_pairing_eq]

theorem presentation_size_add (h : p'.R = p.R) : (p.add p' h).ordered_family_iso = p.ordered_family_iso + p'.ordered_family_iso := by
  have e₁ : height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix (p.add p' h).g (p.add p' h).S) = is_big_o_finset_sum (height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p.g p.S)) (height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p'.g p'.S)) :=
    (congrArg height_bound_of_log_estimate (p.auxiliary_space_sum_bound p' h)).trans (height_bound_sum_reindex _ _)
  have e₂ : flat (prime_degree_bounds_map_cast_int_matrix (p.add p' h).g (p.add p' h).S) = is_big_o_finset_sum (flat (prime_degree_bounds_map_cast_int_matrix p.g p.S)) (flat (prime_degree_bounds_map_cast_int_matrix p'.g p'.S)) :=
    (congrArg flat (p.auxiliary_space_sum_bound p' h)).trans (flat_sum_reindex _ _)
  calc (p.add p' h).ordered_family_iso
      = exists_multiple_of_eigenvalue_mem (is_big_o_finset_sum (height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p.g p.S)) (height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix p'.g p'.S)))
          (generated_sublattice_combine (generated_sublattice_map_2 _ p.auxiliary_space_generated) (generated_sublattice_map_2 _ p'.auxiliary_space_generated)) +
        exists_multiple_of_eigenvalue_mem (is_big_o_finset_sum (flat (prime_degree_bounds_map_cast_int_matrix p.g p.S)) (flat (prime_degree_bounds_map_cast_int_matrix p'.g p'.S)))
          (generated_sublattice_combine (generated_sublattice_comap _ p.auxiliary_space_generated) (generated_sublattice_comap _ p'.auxiliary_space_generated)) :=
        congrArg₂ (· + ·) (cls_eq_of_eventually_eq e₁ _ _) (cls_eq_of_eventually_eq e₂ _ _)
    _ = p.ordered_family_iso + p'.ordered_family_iso := by
        rw [eigenvalue_multiple_add (generated_sublattice_map_2 _ p.auxiliary_space_generated) (generated_sublattice_map_2 _ p'.auxiliary_space_generated),
          eigenvalue_multiple_add (generated_sublattice_comap _ p.auxiliary_space_generated) (generated_sublattice_comap _ p'.auxiliary_space_generated)]
        exact add_add_add_comm _ _ _ _

theorem left_projection_add_eq_reindex : left_projection_matrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (left_projection_matrix p.κ₁ p.κ₂) 0 0 (left_projection_matrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.exists_complementary_rank_minor p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [left_projection_matrix, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem has_value_at_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.local_component_lifting (p.add p' h).g (p.add p' h).S = A.local_component_lifting p.g p.S + A.local_component_lifting p'.g p'.S := by
    have e := local_lift_reindex (Equiv.refl _) (p.exists_complementary_rank_minor p') (Matrix.fromBlocks p.g 0 0 p'.g) (is_big_o_finset_sum p.S p'.S)
    rw [reindex_refl_1, local_component_lifting_block_diag _ _ p.word p'.word] at e
    exact e
  have t₂ : A.local_component_lifting (left_projection_matrix (p.add p' h).κ₁ (p.add p' h).κ₂) (prime_degree_bounds_map_cast_int_matrix (p.add p' h).g (p.add p' h).S) =
      A.local_component_lifting (left_projection_matrix p.κ₁ p.κ₂) (prime_degree_bounds_map_cast_int_matrix p.g p.S) + A.local_component_lifting (left_projection_matrix p'.κ₁ p'.κ₂) (prime_degree_bounds_map_cast_int_matrix p'.g p'.S) := by
    have e := local_lift_reindex (p.exists_complementary_rank_minor p') (Equiv.refl _)
      (Matrix.fromBlocks (left_projection_matrix p.κ₁ p.κ₂) 0 0 (left_projection_matrix p'.κ₁ p'.κ₂)) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix p.g p.S) (prime_degree_bounds_map_cast_int_matrix p'.g p'.S))
    rw [local_component_lifting_block_diag _ _ p.auxiliary_space_generated p'.auxiliary_space_generated, ← left_projection_add_eq_reindex, ← auxiliary_space_sum_bound p p' h] at e
    exact e
  have l : Fin_101.eta_100 (p.add p' h).S = Fin_101.eta_100 p.S + Fin_101.eta_100 p'.S := Fin_101.measure_sum_index_submodule p.S p'.S
  have m : integer_matrix_height (p.add p' h).g = integer_matrix_height p.g + integer_matrix_height p'.g :=
    (matrix_height_reindex_rows _ (p.exists_complementary_rank_minor p').symm).trans (matrix_height_block_diagonal _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end FiniteIndexData

def NumberFieldGenerationBounds (a b : OrderedFamilyIso A) (v : ℝ) : Prop := ∃ p : FiniteIndexData A, p.orbit_matrix_kernel = a ∧ p.ordered_family_iso = b ∧ v ≤ p.val

theorem NumberFieldGenerationBounds.mono {a b : OrderedFamilyIso A} {v v' : ℝ} (h : NumberFieldGenerationBounds a b v) (wed_100 : v' ≤ v) : NumberFieldGenerationBounds a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, wed_100.trans h₃⟩

theorem NumberFieldGenerationBounds.add {a b a' b' : OrderedFamilyIso A} {v v' : ℝ} (h : NumberFieldGenerationBounds a b v) (h' : NumberFieldGenerationBounds a' b' v') : NumberFieldGenerationBounds (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, wed_100⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.eval_weighted_homogeneous_scale p.R p.one_le).R = (p.eval_weighted_homogeneous_scale p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.eval_weighted_homogeneous_scale p'.R p'.one_le).add (p'.eval_weighted_homogeneous_scale p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact eigenvalue_multiple_add p.word p'.word _
  · rw [FiniteIndexData.presentation_size_add, FiniteIndexData.weighted_scale_matrix, FiniteIndexData.weighted_scale_matrix]
  · rw [FiniteIndexData.has_value_at_add, FiniteIndexData.scaled_coordinate_mem_and_valuation, FiniteIndexData.scaled_coordinate_mem_and_valuation]
    linarith

private theorem log_max_one_nat (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem NumberFieldGenerationBounds.prime_degree_bounds_map_cast_int_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    NumberFieldGenerationBounds (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S) (generated_sublattice_map_2 _ h)) (A.local_component_lifting g S - Fin_101.eta_100 S * Real.log (valued_linear_size g) - integer_matrix_height g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : FiniteIndexData A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := injective_mul_vec_reindex_rows hg f
      R := max 1 (valued_linear_size g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S = exists_perm_iff_constant_on_classes f.symm (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S) := auxiliary_space_reindex g f.symm S
  have e₁ : height_bound_of_log_estimate (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S) = DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g S := by
    rw [hI]
    refine subobject_ext fun y => ?_
    rw [mem_left_projection_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact (mem_reindex_iff.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, mem_reindex_iff.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S)) _ + exists_multiple_of_eigenvalue_mem (flat (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S)) _ = _
    rw [generated_element_eq_zero_of_empty (generated_sublattice_comap _ p.auxiliary_space_generated), add_zero, cls_eq_of_eventually_eq e₁ _ (generated_sublattice_map_2 _ h)]
  · have t : A.local_component_lifting p.g p.S = A.local_component_lifting g S := by
      have e := local_lift_reindex (Equiv.refl ι) f.symm g S
      rw [reindex_refl_1] at e
      exact e
    have hn : 0 ≤ A.local_component_lifting (left_projection_matrix κ Empty) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S) := local_component_lifting_nonneg_1 _ p.auxiliary_space_generated
    show _ ≤ A.local_component_lifting p.g p.S + A.local_component_lifting (left_projection_matrix κ Empty) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S) - Fin_101.eta_100 S * Real.log ((max 1 (valued_linear_size g) : ℕ) : ℝ) -
      integer_matrix_height (g.submatrix f id)
    rw [t, log_max_one_nat, matrix_height_reindex_rows]
    linarith

theorem NumberFieldGenerationBounds.mat_100 {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) :
    NumberFieldGenerationBounds (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem (flat S) (generated_sublattice_comap _ h) + exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate S) (generated_sublattice_map_2 _ h))
      (A.local_component_lifting (left_projection_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : FiniteIndexData A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := one_mul_vec_injective
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S = S := auxiliary_space_one S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.flat_value_add e h]
    exact add_comm _ _
  · have t := local_component_lifting_nonneg_1 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.local_component_lifting (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.local_component_lifting (left_projection_matrix ι κ) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix p.g p.S) -
      Fin_101.eta_100 S * Real.log ((1 : ℕ) : ℝ) - integer_matrix_height (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, matrix_height_one, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem NumberFieldGenerationBounds.exists_root_reflection_matrix (c : OrderedFamilyIso A) : ∃ w, NumberFieldGenerationBounds c c w := by
  classical
  induction c using OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top with
  | h ι S h =>
    have o := NumberFieldGenerationBounds.prime_degree_bounds_map_cast_int_matrix (one_mul_vec_injective (ι := ι)) h
    rw [cls_eq_of_eventually_eq (auxiliary_space_one S) _ h] at o
    exact ⟨_, o⟩

theorem NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion : NumberFieldGenerationBounds (0 : OrderedFamilyIso A) 0 0 := by
  have o := NumberFieldGenerationBounds.prime_degree_bounds_map_cast_int_matrix (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (generated_sublattice_bot_1 (A := A))
  rw [generated_element_eq_zero_of_empty (generated_sublattice_map_2 _ generated_sublattice_bot_1)] at o
  refine o.mono ?_
  have t := local_component_lifting_nonneg_1 (0 : Matrix Empty Empty ℤ) (generated_sublattice_bot_1 (A := A))
  simp only [valued_linear_size, integer_matrix_height, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem NumberFieldGenerationBounds.local_data_add_nsmul {a b : OrderedFamilyIso A} {v : ℝ} (h : NumberFieldGenerationBounds a b v) (n : ℕ) : NumberFieldGenerationBounds (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion : NumberFieldGenerationBounds (0 : OrderedFamilyIso A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end Ari_102.FiniteMatrixWeights
