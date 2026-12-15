module

public import P.SublatticeShiftAndTailConditions_M25422

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.MatrixSubmodules_3
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem rank_zero_matrix_nonpos (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.rank_mul_le_of_support φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.rank_eq_zero_of_is_empty (κ := Empty), Matrix.zero_mul] at h

theorem radius_nonneg (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.rank_mul_le_of_support φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.rank_eq_zero_of_is_empty] at h

theorem rank_submatrix_le_1 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.rank_mul_le_of_support φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem rank_submatrix_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (rank_submatrix_le_1 τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := rank_submatrix_le_1 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def rooted_direction_relation (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def select_finite_level (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if rooted_direction_relation 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem filtered_model_lift_eq {l : T} (h : rooted_direction_relation 𝓛 l) (m : 𝓛) : select_finite_level 𝓛 l m = l := by
  rw [select_finite_level, ite_eq_left h, WithTop.untopD_coe]

theorem lift_eq_val_of_not_filtered {s : WithTop T} (h : ¬ rooted_direction_relation 𝓛 s) (m : 𝓛) : select_finite_level 𝓛 s m = m.1 := ite_eq_right h

theorem rooted_direction_relation.exists_coe_of_filtered_lift {s : WithTop T} (h : rooted_direction_relation 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem exists_dominating_term_of_le {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', select_finite_level 𝓛 s m ≤ select_finite_level 𝓛 s' m' := by
  by_cases h' : rooted_direction_relation 𝓛 s'
  · have hs : rooted_direction_relation 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.exists_coe_of_filtered_lift
    obtain ⟨l', rfl⟩ := h'.exists_coe_of_filtered_lift
    exact ⟨m, by rw [filtered_model_lift_eq hs, filtered_model_lift_eq h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : rooted_direction_relation 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.exists_coe_of_filtered_lift
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [filtered_model_lift_eq hs, lift_eq_val_of_not_filtered h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [lift_eq_val_of_not_filtered hs, lift_eq_val_of_not_filtered h']⟩

def finrank_add_one_of_cyclic_ker (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => select_finite_level 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem cyclic_kernel_rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ finrank_add_one_of_cyclic_ker τ 𝓛 φ a t := radius_nonneg τ φ _ _

theorem filtered_rank_zero_matrix (a : κ → WithTop T) : finrank_add_one_of_cyclic_ker τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (rank_zero_matrix_nonpos τ φ _) (cyclic_kernel_rank_nonneg τ 𝓛 φ a 0)

theorem filtered_rank_mul_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    finrank_add_one_of_cyclic_ker τ 𝓛 φ a (s * t) ≤ finrank_add_one_of_cyclic_ker τ 𝓛 φ a t :=
  τ.rank_mul_le_1 φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem filtered_rank_mul_le_left (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : finrank_add_one_of_cyclic_ker τ 𝓛 φ a (s * t) ≤ finrank_add_one_of_cyclic_ker τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → select_finite_level 𝓛 (a i) m ≤ select_finite_level 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (exists_dominating_term_of_le (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [finrank_add_one_of_cyclic_ker, ← e]
  refine τ.rank_mul_le_of_support φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem block_triangular_rank {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    finrank_add_one_of_cyclic_ker τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => select_finite_level 𝓛 (a p.1) p.2) fun p => select_finite_level 𝓛 (a' p.1) p.2) := by
  rw [finrank_add_one_of_cyclic_ker, ← rank_submatrix_eq τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def paired_coordinate_matrix : FilteredMatrixRank_1 ℤ (WithTop T) where
  rk _ a t := ⟨finrank_add_one_of_cyclic_ker τ 𝓛 φ a t, cyclic_kernel_rank_nonneg τ 𝓛 φ a t⟩
  erank_eq_zero_iff_algebraic _ a := NNReal.eq (filtered_rank_zero_matrix τ 𝓛 φ a)
  rank_mul_le_3 _ b a s t _ h := ⟨filtered_rank_mul_le_left τ 𝓛 φ b a s t h, filtered_rank_mul_le_right τ 𝓛 φ a s t⟩
  matrix_family_compatibility_1 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((block_triangular_rank τ 𝓛 φ a a' t 0 t').trans (τ.rank_block_diagonal_1 φ _ _ _ _)),
      (τ.add_rank_le_block_triangular φ _ _ _ _ _).trans (block_triangular_rank τ 𝓛 φ a a' t w t').ge⟩

theorem lifted_rank_eq_model_rank (h_arg_14030 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, rooted_direction_relation 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    finrank_add_one_of_cyclic_ker τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := h_arg_14030.coe_sort
  rw [finrank_add_one_of_cyclic_ker, ← rank_submatrix_eq τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => filtered_model_lift_eq (hl p.1) p.2)

end Ari_102.MatrixSubmodules_3
