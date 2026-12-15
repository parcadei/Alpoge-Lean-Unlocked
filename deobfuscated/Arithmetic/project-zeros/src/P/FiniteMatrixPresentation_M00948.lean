module

public import P.ExistsBoundAfterMatrixMap_M80787
public import P.GeneralPosition_M56010

@[expose] public section

open Matrix
noncomputable section
namespace Ari_102.MatrixSubspace

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def exists_local_modular_solution (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (arithmeticAction_1 W k)).map (arithmeticAction_1 W p)

variable {U}

theorem mem_solution_space_iff {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ exists_local_modular_solution U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ arithmeticAction_1 W k y = 0 ∧ arithmeticAction_1 W p y = x := by
  simp only [exists_local_modular_solution, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem sum_elim_eq_zero_iff {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem from_rows_action_eq_zero {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction_1 W (fromRows k k') y = 0 ↔ arithmeticAction_1 W k y = 0 ∧ arithmeticAction_1 W k' y = 0 := by
  rw [arithmetic_action_from_rows]
  exact sum_elim_eq_zero_iff

theorem sum_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction_1 W (fromBlocks k 0 0 k') y = 0 ↔
      arithmeticAction_1 W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction_1 W k' (fun j => y (.inr j)) = 0 := by
  rw [matrix_action_from_blocks]
  simp only [zero_matrix_action, add_zero, zero_add]
  exact sum_elim_eq_zero_iff

theorem block_action_elimination {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ exists_local_modular_solution U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction_1 W k (Sum.elim y z) = 0 ∧ arithmeticAction_1 W p (Sum.elim y z) = x := by
  rw [mem_solution_space_iff]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem modular_solution_zero_eq_bot (a : ν → T) (k : Matrix μ ν R) : exists_local_modular_solution U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := mem_solution_space_iff.1 hx
  exact (Submodule.mem_bot R).2 (zero_matrix_action y)

theorem paired_bounds_base_change [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (exists_local_modular_solution U a k p).map (arithmeticAction_1 W t) = exists_local_modular_solution U a k (t * p) := by
  rw [exists_local_modular_solution, exists_local_modular_solution, arithmetic_action_mul_1, Submodule.map_comp]

theorem modular_solution_append_rows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    exists_local_modular_solution U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction_1 W t) = exists_local_modular_solution U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, mem_solution_space_iff,
    from_rows_action_eq_zero, matrix_mul_action_eq_comp_apply]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem modular_solution_block_sum (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    exists_local_modular_solution U a k p ⊔ exists_local_modular_solution U a' k' p' =
      exists_local_modular_solution U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, block_action_elimination]
  simp only [sum_action_eq_zero_iff, arithmetic_action_from_cols, Sum.elim_inl, Sum.elim_inr, mem_solution_space_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem modular_solution_block_difference (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : exists_local_modular_solution U a k p ⊓ exists_local_modular_solution U a' k' p' =
      exists_local_modular_solution U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, block_action_elimination, mem_solution_space_iff, mem_solution_space_iff]
  simp only [from_rows_action_eq_zero, sum_action_eq_zero_iff, arithmetic_action_from_cols, arithmetic_action_neg_1, zero_matrix_action, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem modular_solution_constant_extension [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (exists_local_modular_solution U a k p).comap (arithmeticAction_1 W t) =
      exists_local_modular_solution U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, mem_solution_space_iff, block_action_elimination]
  simp only [from_rows_action_eq_zero, arithmetic_action_from_cols, arithmetic_action_neg_1, zero_matrix_action, one_matrix_action, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

structure FiniteMatrixPresentation (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [h_arg_6353 : Fintype ν]
  [h_arg_3307 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FiniteMatrixPresentation.h_arg_6353 FiniteMatrixPresentation.h_arg_3307

variable (U) in
def FiniteMatrixPresentation.val (w : FiniteMatrixPresentation R T ι) : Submodule R (ι → W) := exists_local_modular_solution U w.a w.k w.p

theorem finite_matrix_presentation_range {t₀ : T} (h₀ : U t₀ = ⊤) :
    SubmoduleFamilyAxioms R W fun ι => Set.range (FiniteMatrixPresentation.val U : FiniteMatrixPresentation R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨FiniteMatrixPresentation.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, modular_solution_zero_eq_bot _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨FiniteMatrixPresentation.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (modular_solution_block_difference _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨FiniteMatrixPresentation.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (modular_solution_block_sum _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨FiniteMatrixPresentation.mk w.a w.k (t * w.p), (paired_bounds_base_change _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨FiniteMatrixPresentation.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (modular_solution_constant_extension h₀ _ _ _ _).symm⟩

theorem modular_solution_eq_sup_images (a : ν → T) (t : Matrix κ ν R) : exists_local_modular_solution U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (arithmeticAction_1 W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [arithmetic_action_zero, LinearMap.ker_zero]
  rw [exists_local_modular_solution, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [binary_map_apply_eq_sum, Pi.single_apply]

end Ari_102.MatrixSubspace
