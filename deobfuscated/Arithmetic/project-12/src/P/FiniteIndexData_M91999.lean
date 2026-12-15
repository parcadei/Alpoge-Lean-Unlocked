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
  simp [integer_matrix_height, hq]

theorem matrix_height_reindex_rows (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : integer_matrix_height (g.submatrix f id) = integer_matrix_height g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem integer_matrix_height_from_rows (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    integer_matrix_height (Matrix.fromRows g g') = integer_matrix_height g + integer_matrix_height g' := by
  simp only [integer_matrix_height, Fintype.sum_sum_type]; rfl

theorem matrix_height_block_diagonal (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    integer_matrix_height (Matrix.fromBlocks g 0 0 g') = integer_matrix_height g + integer_matrix_height g' := by
  simp [integer_matrix_height, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem matrix_height_one [DecidableEq ι] : integer_matrix_height (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [integer_matrix_height, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem one_mul_vec_injective [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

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
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem weighted_scale_matrix (q : ℕ) (hq : 1 ≤ q) : (p.eval_weighted_homogeneous_scale q hq).ordered_family_iso = p.ordered_family_iso := by
  have h : prime_degree_bounds_map_cast_int_matrix ((q : ℤ) • p.g) p.S = prime_degree_bounds_map_cast_int_matrix p.g p.S := auxiliary_space_smul (by omega) _ _
  exact congrArg₂ _ (cls_eq_of_eventually_eq (congrArg _ h) _ _) (cls_eq_of_eventually_eq (congrArg _ h) _ _)

theorem scaled_coordinate_mem_and_valuation (q : ℕ) (hq : 1 ≤ q) : (p.eval_weighted_homogeneous_scale q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.local_component_lifting ((q : ℤ) • p.g) p.S + A.local_component_lifting (left_projection_matrix p.κ₁ p.κ₂) (prime_degree_bounds_map_cast_int_matrix ((q : ℤ) • p.g) p.S) -
    Fin_101.eta_100 p.S * Real.log (q * p.R : ℕ) - integer_matrix_height ((q : ℤ) • p.g) = _
  rw [local_lift_scale hq p.inj p.word, auxiliary_space_smul hq', matrix_height_smul hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev exists_complementary_rank_minor : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem injective_block_submatrix_mul_vec : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.exists_complementary_rank_minor p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.exists_complementary_rank_minor p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : FiniteIndexData A where
  S := is_big_o_finset_sum p.S p'.S
  word := generated_sublattice_combine p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.exists_complementary_rank_minor p').symm id
  inj := p.injective_block_submatrix_mul_vec p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem auxiliary_space_sum_bound (h : p'.R = p.R) :
    prime_degree_bounds_map_cast_int_matrix (p.add p' h).g (p.add p' h).S = exists_perm_iff_constant_on_classes (p.exists_complementary_rank_minor p') (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix p.g p.S) (prime_degree_bounds_map_cast_int_matrix p'.g p'.S)) :=
  (auxiliary_space_reindex _ _ _).trans (congrArg _ (auxiliary_space_pairing_eq _ _ _ _))

theorem presentation_size_add (h : p'.R = p.R) : (p.add p' h).ordered_family_iso = p.ordered_family_iso + p'.ordered_family_iso := by
  rw [ordered_family_iso, ordered_family_iso, ordered_family_iso, add_add_add_comm]
  refine congrArg₂ _ (cls_eq_of_eventually_eq ?_ _ _) (cls_eq_of_eventually_eq ?_ _ _)
  · rw [auxiliary_space_sum_bound]; exact height_bound_sum_reindex _ _
  · rw [auxiliary_space_sum_bound]; exact flat_sum_reindex _ _

theorem left_projection_add_eq_reindex : left_projection_matrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (left_projection_matrix p.κ₁ p.κ₂) 0 0 (left_projection_matrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.exists_complementary_rank_minor p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [left_projection_matrix]
  all_goals congr 1; simp

theorem has_value_at_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.local_component_lifting (p.add p' h).g (p.add p' h).S = A.local_component_lifting p.g p.S + A.local_component_lifting p'.g p'.S := by
    rw [← local_component_lifting_block_diag _ _ p.word p'.word, ← local_lift_reindex (.refl _) (p.exists_complementary_rank_minor p'), reindex_refl_1]; rfl
  have h₂ : A.local_component_lifting (left_projection_matrix _ _) (prime_degree_bounds_map_cast_int_matrix (p.add p' h).g (p.add p' h).S) =
      A.local_component_lifting (left_projection_matrix _ _) (prime_degree_bounds_map_cast_int_matrix p.g p.S) + A.local_component_lifting (left_projection_matrix _ _) (prime_degree_bounds_map_cast_int_matrix p'.g p'.S) := by
    rw [auxiliary_space_sum_bound, ← local_component_lifting_block_diag _ _ p.auxiliary_space_generated p'.auxiliary_space_generated, ← local_lift_reindex (p.exists_complementary_rank_minor p') (.refl _), ← left_projection_add_eq_reindex]; rfl
  have h₃ : Fin_101.eta_100 (p.add p' h).S = Fin_101.eta_100 p.S + Fin_101.eta_100 p'.S := Fin_101.measure_sum_index_submodule _ _
  have h₄ : integer_matrix_height (p.add p' h).g = integer_matrix_height p.g + integer_matrix_height p'.g :=
    (matrix_height_reindex_rows _ _).trans (matrix_height_block_diagonal _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end FiniteIndexData

def NumberFieldGenerationBounds (a b : OrderedFamilyIso A) (v : ℝ) : Prop := ∃ p : FiniteIndexData A, p.orbit_matrix_kernel = a ∧ p.ordered_family_iso = b ∧ v ≤ p.val

theorem NumberFieldGenerationBounds.mono {a b : OrderedFamilyIso A} {v v' : ℝ} (h : NumberFieldGenerationBounds a b v) (wed_100 : v' ≤ v) : NumberFieldGenerationBounds a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, wed_100.trans h₃⟩

theorem NumberFieldGenerationBounds.add {a b a' b' : OrderedFamilyIso A} {v v' : ℝ} (h : NumberFieldGenerationBounds a b v) (h' : NumberFieldGenerationBounds a' b' v') : NumberFieldGenerationBounds (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.eval_weighted_homogeneous_scale p.R p.one_le).R = (p.eval_weighted_homogeneous_scale p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.eval_weighted_homogeneous_scale p'.R p'.one_le).add (p'.eval_weighted_homogeneous_scale p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [FiniteIndexData.presentation_size_add, FiniteIndexData.weighted_scale_matrix, FiniteIndexData.weighted_scale_matrix]
  · rw [FiniteIndexData.has_value_at_add, FiniteIndexData.scaled_coordinate_mem_and_valuation, FiniteIndexData.scaled_coordinate_mem_and_valuation]
    exact add_le_add h h'

theorem NumberFieldGenerationBounds.prime_degree_bounds_map_cast_int_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    NumberFieldGenerationBounds (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem (prime_degree_bounds_map_cast_int_matrix g S) (generated_sublattice_map_2 _ h)) (A.local_component_lifting g S - Fin_101.eta_100 S * Real.log (valued_linear_size g) - integer_matrix_height g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : left_projection_matrix κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, left_projection_matrix, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (valued_linear_size g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [FiniteIndexData.ordered_family_iso, generated_element_eq_zero_of_empty (S := flat _), add_zero]
    exact cls_eq_of_eventually_eq ((arithmetic_action_mul_image _ g' S).symm.trans (congrArg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix · S) hp)) _ _
  · have h₁ := local_lifting_bound (left_projection_matrix κ Empty) g' h
    have h₂ : Real.log (max 1 (valued_linear_size g) : ℕ) = Real.log (valued_linear_size g) := by
      rcases valued_linear_size g with _ | n <;> simp
    have h₃ : integer_matrix_height g' = integer_matrix_height g := by rw [hg', integer_matrix_height_from_rows]; simp [integer_matrix_height]
    rw [hp] at h₁
    change _ ≤ A.local_component_lifting g' S + A.local_component_lifting (left_projection_matrix κ Empty) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix g' S) - Fin_101.eta_100 S * Real.log (max 1 (valued_linear_size g) : ℕ) -
      integer_matrix_height g'
    rw [h₂, h₃]
    linarith

theorem NumberFieldGenerationBounds.mat_100 {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) :
    NumberFieldGenerationBounds (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem (flat S) (generated_sublattice_comap _ h) + exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate S) (generated_sublattice_map_2 _ h))
      (A.local_component_lifting (left_projection_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, one_mul_vec_injective, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [FiniteIndexData.ordered_family_iso, add_comm]
    exact congrArg₂ _ (cls_eq_of_eventually_eq (congrArg _ (auxiliary_space_one S)) _ _) (cls_eq_of_eventually_eq (congrArg _ (auxiliary_space_one S)) _ _)
  · have h₁ := local_component_lifting_nonneg_1 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.local_component_lifting 1 S + A.local_component_lifting (left_projection_matrix ι κ) (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix 1 S) - Fin_101.eta_100 S * Real.log (1 : ℕ) - integer_matrix_height 1
    rw [auxiliary_space_one, matrix_height_one, Nat.cast_one, Real.log_one]
    linarith

theorem NumberFieldGenerationBounds.exists_root_reflection_matrix (c : OrderedFamilyIso A) : ∃ w, NumberFieldGenerationBounds c c w := by
  classical
  induction c using OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top with | _ ι S h
  have h₁ := NumberFieldGenerationBounds.prime_degree_bounds_map_cast_int_matrix one_mul_vec_injective h
  exact ⟨_, cls_eq_of_eventually_eq (auxiliary_space_one S) _ h ▸ h₁⟩

theorem NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion : NumberFieldGenerationBounds (0 : OrderedFamilyIso A) 0 0 := by
  have h₁ := NumberFieldGenerationBounds.mat_100 (A := A) (ι := Empty) (κ := Empty) (S := ⊥) generated_sublattice_bot_1
  simp only [generated_element_eq_zero_of_empty, add_zero] at h₁
  exact h₁.mono (by simpa using local_component_lifting_nonneg_1 _ generated_sublattice_bot_1)

theorem NumberFieldGenerationBounds.local_data_add_nsmul {a b : OrderedFamilyIso A} {v : ℝ} (h : NumberFieldGenerationBounds a b v) (n : ℕ) : NumberFieldGenerationBounds (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using NumberFieldGenerationBounds.exists_bounded_local_ideal_expansion
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end Ari_102.FiniteMatrixWeights
