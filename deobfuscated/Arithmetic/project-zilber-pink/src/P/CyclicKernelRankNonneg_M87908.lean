module
public import P.SublatticeShiftAndTailConditions_M25422

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.MatrixSubmodules_3
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem rank_zero_matrix_nonpos (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.rank_mul_le_of_support φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.rank_eq_zero_of_is_empty φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem radius_nonneg (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.rank_mul_le_of_support φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.rank_eq_zero_of_is_empty φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem rank_submatrix_le_1 (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.rank_mul_le_of_support φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun eva_108 => hk (Matrix.one_apply_ne eva_108)
  exact h i

theorem rank_submatrix_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (rank_submatrix_le_1 τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := rank_submatrix_le_1 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def rooted_direction_relation (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def select_finite_level (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if rooted_direction_relation 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem filtered_model_lift_eq {l : T} (h : rooted_direction_relation 𝓛 l) (m : 𝓛) : select_finite_level 𝓛 l m = l := by
  simp [select_finite_level, h]

theorem lift_eq_val_of_not_filtered {s : WithTop T} (h : ¬ rooted_direction_relation 𝓛 s) (m : 𝓛) : select_finite_level 𝓛 s m = m.1 := by
  simp [select_finite_level, h]

theorem rooted_direction_relation.exists_coe_of_filtered_lift {s : WithTop T} (h : rooted_direction_relation 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem exists_dominating_term_of_le {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', select_finite_level 𝓛 s m ≤ select_finite_level 𝓛 s' m' := by
  by_cases hb : rooted_direction_relation 𝓛 s'
  ·
    have ha : rooted_direction_relation 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.exists_coe_of_filtered_lift
    obtain ⟨y, rfl⟩ := hb.exists_coe_of_filtered_lift
    exact ⟨m, by rw [filtered_model_lift_eq ha, filtered_model_lift_eq hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : rooted_direction_relation 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.exists_coe_of_filtered_lift
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [filtered_model_lift_eq ha, lift_eq_val_of_not_filtered hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (lift_eq_val_of_not_filtered ha m).trans_le (lift_eq_val_of_not_filtered hb m).ge⟩

def finrank_add_one_of_cyclic_ker (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => select_finite_level 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem cyclic_kernel_rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ finrank_add_one_of_cyclic_ker τ 𝓛 φ a t := radius_nonneg τ φ _ _

theorem filtered_rank_zero_matrix (a : κ → WithTop T) : finrank_add_one_of_cyclic_ker τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (cyclic_kernel_rank_nonneg τ 𝓛 φ a 0)
  rw [finrank_add_one_of_cyclic_ker, Matrix.submatrix_zero]
  exact rank_zero_matrix_nonpos τ φ _

theorem filtered_rank_mul_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    finrank_add_one_of_cyclic_ker τ 𝓛 φ a (s * t) ≤ finrank_add_one_of_cyclic_ker τ 𝓛 φ a t := τ.rank_mul_le_1 φ s (t.submatrix id Prod.fst) _

theorem filtered_rank_mul_le_left (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : finrank_add_one_of_cyclic_ker τ 𝓛 φ a (s * t) ≤ finrank_add_one_of_cyclic_ker τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (exists_dominating_term_of_le hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold finrank_add_one_of_cyclic_ker
  refine Eq.trans_le ?_ (τ.rank_mul_le_of_support φ (s.submatrix id Prod.fst) _ q (fun p => select_finite_level 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (exists_dominating_term_of_le (h k i hki) m').choose_spec

theorem block_triangular_rank {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    finrank_add_one_of_cyclic_ker τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => select_finite_level 𝓛 (a p.1) p.2) fun p => select_finite_level 𝓛 (a' p.1) p.2) := by
  unfold finrank_add_one_of_cyclic_ker
  rw [← rank_submatrix_eq τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def paired_coordinate_matrix : FilteredMatrixRank_1 ℤ (WithTop T) where
  rk _ a t := ⟨finrank_add_one_of_cyclic_ker τ 𝓛 φ a t, cyclic_kernel_rank_nonneg τ 𝓛 φ a t⟩
  erank_eq_zero_iff_algebraic _ a := NNReal.eq (filtered_rank_zero_matrix τ 𝓛 φ a)
  rank_mul_le_3 _ b a s t _ h := ⟨filtered_rank_mul_le_left τ 𝓛 φ b a s t h, filtered_rank_mul_le_right τ 𝓛 φ a s t⟩
  matrix_family_compatibility_1 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((block_triangular_rank τ 𝓛 φ a a' t 0 t').trans (τ.rank_block_diagonal_1 φ _ _ _ _)),
      (τ.add_rank_le_block_triangular φ _ _ _ _ _).trans (block_triangular_rank τ 𝓛 φ a a' t w t').ge⟩

theorem lifted_rank_eq_model_rank (h_arg_14030 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, rooted_direction_relation 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    finrank_add_one_of_cyclic_ker τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := h_arg_14030.to_subtype
  unfold finrank_add_one_of_cyclic_ker
  rw [← rank_submatrix_eq τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact filtered_model_lift_eq (hl p.1) p.2

end Ari_102.MatrixSubmodules_3
