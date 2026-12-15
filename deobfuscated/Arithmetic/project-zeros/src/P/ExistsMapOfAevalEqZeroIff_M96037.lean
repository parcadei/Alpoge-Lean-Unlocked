module

public import P.IndexedAuxiliaryPolynomial_M67033
public import P.RelEqMapAddKernel_M41945
public import P.RelAntitoneRight_M18295

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

open Ari_102 Ari_102.DenseRationalPlaceSystem Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace PolynomialLocus

attribute [-instance] AddCommGroup.toIntModule

variable {T : Closed_1}

def exists_map_of_aeval_eq_zero_iff (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def diagonal_initial_segment_projection (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem coordinate_inclusion_apply (j : Fin k) (y : ι → T.toint_102.W) (p : ι × Fin k) :
    arithmeticAction_1 T.toint_102.W (exists_map_of_aeval_eq_zero_iff ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [binary_map_apply_eq_sum]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [exists_map_of_aeval_eq_zero_iff, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.toint_102.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [exists_map_of_aeval_eq_zero_iff, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.toint_102.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [exists_map_of_aeval_eq_zero_iff, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.toint_102.mod.zero_smul _

theorem truncation_action_apply (n : ℕ) (x : ι × Fin k → T.toint_102.W)
    (p : ι × Fin k) : arithmeticAction_1 T.toint_102.W (diagonal_initial_segment_projection ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single p (fun q _ hq => by
      rw [diagonal_initial_segment_projection, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.toint_102.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), diagonal_initial_segment_projection,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.toint_102.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.toint_102.mod.zero_smul _

theorem sum_embeddings_restrict_1 (x : ι × Fin k → T.toint_102.W) :
    ∑ j, arithmeticAction_1 T.toint_102.W (exists_map_of_aeval_eq_zero_iff ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [coordinate_inclusion_apply]

omit [Fintype ι] in
theorem low_eq_single (m : Fin k) : low ι m = diagonal_initial_segment_projection ι k m := by
  unfold low diagonal_initial_segment_projection
  congr 1

theorem mem_weighted_product_iff (J : Fin k → T.Sub ι) (x : ι × Fin k → T.toint_102.W) :
    x ∈ (int_102.Sub.wei_100 J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  int_102.Sub.mem_weighted_product_iff

theorem coordinate_product_eq_sup_inclusions (J : Fin k → T.Sub ι) :
    int_102.Sub.wei_100 J = Finset.univ.sup fun j => (J j).map (exists_map_of_aeval_eq_zero_iff ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (int_102.Sub.wei_100 J).1 ≤ (Finset.univ.sup fun j => (J j).map (exists_map_of_aeval_eq_zero_iff ι j)).1
    rw [int_102.Sub.finset_sup_val]
    intro x hx
    rw [← sum_embeddings_restrict_1 x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (exists_map_of_aeval_eq_zero_iff ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((mem_weighted_product_iff J x).1 hx j))
  · show ((J j).map (exists_map_of_aeval_eq_zero_iff ι j)).1 ≤ (int_102.Sub.wei_100 J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (mem_weighted_product_iff J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (arithmeticAction_1 T.toint_102.W (exists_map_of_aeval_eq_zero_iff ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [coordinate_inclusion_apply]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (arithmeticAction_1 T.toint_102.W (exists_map_of_aeval_eq_zero_iff ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [coordinate_inclusion_apply, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem mem_comap_bot_iff (n : ℕ) (x : ι × Fin k → T.toint_102.W) :
    x ∈ (int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show arithmeticAction_1 T.toint_102.W (diagonal_initial_segment_projection ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toint_102.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [truncation_action_apply]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem mem_projection_kernel_iff (m : Fin k) (x : ι × Fin k → T.toint_102.W) :
    x ∈ (int_102.Sub.exi_108 (block_projection_matrix ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show arithmeticAction_1 T.toint_102.W (block_projection_matrix ι m) x ∈ (⊥ : Submodule ℤ (ι → T.toint_102.W)) ↔ _
  rw [Submodule.mem_bot, block_projection_matrix, action_select_eq_comp, funext_iff]
  exact Iff.rfl

theorem map_bot_coordinate_matrix (S : T.Sub (ι × Fin k)) :
    S ≤ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [mem_comap_bot_iff]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem full_truncation_kernel_eq_bot : int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [mem_comap_bot_iff]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toint_102.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem successor_truncation_kernel_decomposition (m : Fin k) :
    int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ int_102.Sub.exi_108 (block_projection_matrix ι m) (⊥ : T.Sub ι) =
      int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (int_102.Sub.exi_108 (block_projection_matrix ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, mem_comap_bot_iff, mem_projection_kernel_iff, mem_comap_bot_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem projection_map_le_factor (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ int_102.Sub.wei_100 J) : S.map (block_projection_matrix ι m) ≤ J m := by
  have hS' : S.1 ≤ (int_102.Sub.wei_100 J).1 := hS
  show (S.map (block_projection_matrix ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (mem_weighted_product_iff J x).1 (hS' hx) m
  rwa [block_projection_matrix, action_select_eq_comp]

end PolynomialLocus

open PolynomialLocus

theorem coordinate_product_mem (T : Closed_1) (J : Fin k → T.Sub ι) (blo_104 : ∀ v, J v ∈ T.C ι) :
    int_102.Sub.wei_100 J ∈ T.C (ι × Fin k) := by
  rw [coordinate_product_eq_sup_inclusions]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.matrix_mem_1 _ _ (blo_104 j)

theorem intertwining_intersection_bound (T : Closed_1) (J : Fin k → T.Sub ι) (blo_104 : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (h_loc_13168 : B ≤ int_102.Sub.wei_100 J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ int_102.Sub.exi_108 (low ι m) ⊥).map (block_projection_matrix ι m)) :
    T.rel (int_102.Sub.wei_100 J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (int_102.Sub.wei_100 J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (int_102.Sub.wei_100 J ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k n) ⊥)
        (B ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (map_bot_coordinate_matrix _),
        inf_eq_left.2 (map_bot_coordinate_matrix _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : int_102.Sub.wei_100 J ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.subspace_correspondence_inf_matrix _ _ (coordinate_product_mem T J blo_104) _ (T.bot_mem' _)
      have hB' : B ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.subspace_correspondence_inf_matrix _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) ⊥ ≤ int_102.Sub.wei_100 J ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) ⊥ :=
        inf_le_inf_right _ h_loc_13168
      have split := rel_eq_map_add_kernel T hA hB' hle (block_projection_matrix ι m)
      rw [inf_assoc, inf_assoc, successor_truncation_kernel_decomposition] at split
      have h_loc_23711 := hW m
      rw [low_eq_single] at h_loc_23711
      have is_unit_of_matrix_base_change : T.rel ((int_102.Sub.wei_100 J ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) ⊥).map (block_projection_matrix ι m))
          ((B ⊓ int_102.Sub.exi_108 (diagonal_initial_segment_projection ι k m) ⊥).map (block_projection_matrix ι m)) ≤ T.rel (J m) (W m) :=
        (PrimeMatrixPolynomials.rel_monotone_left T (projection_map_le_factor J m inf_le_left)).trans
          (PrimeMatrixPolynomials.rel_antitone_right_1 T h_loc_23711)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add is_unit_of_matrix_base_change le_rfl)
  have hk := key k le_rfl
  rw [full_truncation_kernel_eq_bot, inf_bot_eq, inf_bot_eq, T.ree_100 (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors
