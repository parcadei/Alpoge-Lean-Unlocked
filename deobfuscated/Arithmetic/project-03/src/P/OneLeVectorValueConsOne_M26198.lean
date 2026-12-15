module
public import P.RecursiveIndependenceBound_M48537
public import P.FormHeightNonneg_M52458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem one_le_infinite_norm_cons_one (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ infiniteNorm_1 w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold infiniteNorm_1
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem one_le_vector_value_cons_one (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ finite_place_vector_value v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold finite_place_vector_value
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem one_le_relative_height_cons_one {m : ℕ} (l : Fin m → F) : 1 ≤ relativeLogHeight_1 (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold relativeLogHeight_1
  have h1 : 1 ≤ ∏ w : InfinitePlace F, infiniteNorm_1 w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infinite_norm_cons_one w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, finite_place_vector_value v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => one_le_vector_value_cons_one v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem infinite_norm_cons_single (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    infiniteNorm_1 w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (one_le_infinite_norm_cons_one w _)
  unfold infiniteNorm_1
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem finite_value_cons_single (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    finite_place_vector_value v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (one_le_vector_value_cons_one v _)
  unfold finite_place_vector_value
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem form_height_singleton {m : ℕ} (j : Fin m) : formHeight_1 (Pi.single j 1 : Fin m → F) = 0 := by
  unfold formHeight_1 affineHeight_1 relativeLogHeight_1
  simp [infinite_norm_cons_single, finite_value_cons_single]

theorem list_height_coordinate_forms {n : ℕ} (α : Fin n → F) : listHeight_1 (augmented_coordinate_family α) = formHeight_1 α := by
  unfold listHeight_1
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [augmented_coordinate_family]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [augmented_coordinate_family]
  · simp only [augmented_coordinate_family, Fin.cons_succ]
    rw [form_height_singleton]
    exact form_height_nonneg_1 α

theorem linear_forms_height_eq_tuple_height {n : ℕ} (α : Fin n → F) : linear_forms_height_1 (augmented_coordinate_family α) = field_tuple_height α := by
  unfold linear_forms_height_1 field_tuple_height
  rw [list_height_coordinate_forms]

theorem coordinate_action_diagonal {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    augmented_coordinate_family α (insert_index i₀ i₀) = α := by
  simp [augmented_coordinate_family, insert_index]

theorem map_basis_eq_single {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    augmented_coordinate_family α (insert_index i₀ i) = Pi.single i 1 := by
  simp [augmented_coordinate_family, insert_index, h]

theorem linear_independent_replaced_coordinate {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => augmented_coordinate_family α (insert_index i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * augmented_coordinate_family α (insert_index i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * augmented_coordinate_family α (insert_index i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, coordinate_action_diagonal]
      · intro i _ hi
        rw [map_basis_eq_single α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * augmented_coordinate_family α (insert_index i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, map_basis_eq_single α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases matrix_comparison_of_local_data : k = i₀
        · rw [matrix_comparison_of_local_data, hc0, zero_mul]
        · rw [map_basis_eq_single α matrix_comparison_of_local_data, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem sum_embedding_single (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem abs_coord_le_integer_height {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ integer_vector_height x := by
  unfold integer_vector_height
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem prod_forms_le_height {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (augmented_coordinate_family α (insert_index i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * integer_vector_height x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [coordinate_action_diagonal]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (augmented_coordinate_family α (insert_index i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, integer_vector_height x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [map_basis_eq_single α (Finset.ne_of_mem_erase hi), sum_embedding_single,
          Complex.norm_intCast]
        exact abs_coord_le_integer_height x i
    _ = integer_vector_height x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem linear_forms_independence_bound : independence_condition_2 := fun _ _ _ _ α i₀ h =>
  ⟨linear_independent_replaced_coordinate α i₀ h, linear_forms_height_eq_tuple_height α, fun σ x => prod_forms_le_height α i₀ σ x⟩

end w_arith.Roth_1.Subspace_1
