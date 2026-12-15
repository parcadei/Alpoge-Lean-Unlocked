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
  simp only [exists_local_modular_solution, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem from_rows_action_eq_zero {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction_1 W (fromRows k k') y = 0 ↔ arithmeticAction_1 W k y = 0 ∧ arithmeticAction_1 W k' y = 0 := by
  simp only [arithmetic_action_from_rows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem sum_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction_1 W (fromBlocks k 0 0 k') y = 0 ↔ arithmeticAction_1 W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction_1 W k' (fun j => y (.inr j)) = 0 := by
  simp only [matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem block_action_elimination {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ exists_local_modular_solution U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction_1 W k (Sum.elim y z) = 0 ∧ arithmeticAction_1 W p (Sum.elim y z) = x := by
  rw [mem_solution_space_iff]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem modular_solution_zero_eq_bot (a : ν → T) (k : Matrix μ ν R) : exists_local_modular_solution U a k (0 : Matrix ι ν R) = ⊥ := by simp [exists_local_modular_solution]

theorem paired_bounds_base_change [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (exists_local_modular_solution U a k p).map (arithmeticAction_1 W t) = exists_local_modular_solution U a k (t * p) := by
  rw [exists_local_modular_solution, exists_local_modular_solution, arithmetic_action_mul_1, Submodule.map_comp]

theorem modular_solution_append_rows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    exists_local_modular_solution U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction_1 W t) = exists_local_modular_solution U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, mem_solution_space_iff, from_rows_action_eq_zero, matrix_mul_action_eq_comp_apply]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem modular_solution_block_sum (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    exists_local_modular_solution U a k p ⊔ exists_local_modular_solution U a' k' p' = exists_local_modular_solution U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, block_action_elimination, sum_action_eq_zero_iff, arithmetic_action_from_cols, Sum.elim_inl, Sum.elim_inr]
  simp only [mem_solution_space_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem modular_solution_block_difference (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : exists_local_modular_solution U a k p ⊓ exists_local_modular_solution U a' k' p' =
      exists_local_modular_solution U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, block_action_elimination, from_rows_action_eq_zero, sum_action_eq_zero_iff, arithmetic_action_from_cols, Sum.elim_inl,
    Sum.elim_inr, arithmetic_action_neg_1, zero_matrix_action, add_zero, add_neg_eq_zero]
  simp only [mem_solution_space_iff]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem modular_solution_constant_extension [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (exists_local_modular_solution U a k p).comap (arithmeticAction_1 W t) =
      exists_local_modular_solution U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, block_action_elimination, from_rows_action_eq_zero, arithmetic_action_from_cols, Sum.elim_inl,
    Sum.elim_inr, arithmetic_action_neg_1, zero_matrix_action, one_matrix_action, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [mem_solution_space_iff]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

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

theorem finite_matrix_presentation_range {t₀ : T} (h₀ : U t₀ = ⊤) : SubmoduleFamilyAxioms R W fun ι => Set.range (FiniteMatrixPresentation.val U : FiniteMatrixPresentation R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, modular_solution_zero_eq_bot _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (modular_solution_block_difference w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (modular_solution_block_sum w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (paired_bounds_base_change w.a w.k w.p t).symm⟩
  mem_comap_of_mem_fixed := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (modular_solution_constant_extension h₀ w.a w.k w.p t).symm⟩

theorem modular_solution_eq_sup_images (a : ν → T) (t : Matrix κ ν R) : exists_local_modular_solution U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := mem_solution_space_iff.1 hx
    have : arithmeticAction_1 W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [binary_map_apply_eq_sum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_solution_space_iff.2 ⟨Pi.single i u, fun j => ?_, zero_matrix_action _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [binary_map_apply_eq_sum, Pi.single_apply]

end Ari_102.MatrixSubspace
