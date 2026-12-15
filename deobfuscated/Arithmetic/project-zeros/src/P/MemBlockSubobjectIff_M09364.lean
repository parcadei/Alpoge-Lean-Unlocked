module

public import P.BlockSubobject_M00675
import P.GeneratedSupAndBound_M08141

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace MatrixSubmodules_6

def block_projection_matrix_2 (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  Ari_102.complexity_select_option ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def right_block_projection (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  Ari_102.complexity_select_option ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem fin_matrix_coordinate {m : ℕ} (j : Fin m) : block_projection_matrix_1 (κ := κ) j = Ari_102.complexity_select_option ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [block_projection_matrix_1, Ari_102.complexity_select_option, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem mem_block_subobject_iff {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (block_subobject G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, Ari_102.arithmeticAction_1 A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold block_subobject
  rw [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem generated_sublattice_block {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.GeneratedSublattice G) (j : ℕ) : A.GeneratedSublattice (block_subobject G j) :=
  DenseRationalPlaceSystem.generated_sublattice_inf hG (DenseRationalPlaceSystem.generated_sublattice_comap _ DenseRationalPlaceSystem.generated_sublattice_bot_1)

theorem block_subobject_zero {m : ℕ} (G : A.M.Sub (Fin m × κ)) : block_subobject G 0 = G := by
  refine int_102.Sub.ext fun x => ?_
  rw [mem_block_subobject_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem block_subobject_end {m : ℕ} (G : A.M.Sub (Fin m × κ)) : block_subobject G m = ⊥ := by
  refine int_102.Sub.ext fun x => ?_
  rw [mem_block_subobject_iff, int_102.Sub.bot_val, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem block_subobject_inf {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    block_subobject G j ⊓ int_102.Sub.exi_108 (block_projection_matrix_1 (κ := κ) j) ⊥ = block_subobject G ((j : ℕ) + 1) := by
  refine int_102.Sub.ext fun x => ?_
  rw [int_102.Sub.inf_val, Submodule.mem_inf, mem_block_subobject_iff, mem_block_subobject_iff, fin_matrix_coordinate,
    int_102.Sub.mem_selection_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem block_subobject_map {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (block_subobject G j).map (block_projection_matrix_2 κ a b) = block_subobject (G.map (block_projection_matrix_2 κ a b)) j := by
  refine int_102.Sub.ext fun y => ?_
  rw [block_projection_matrix_2, int_102.Sub.mem_map_reindex_iff, mem_block_subobject_iff, int_102.Sub.mem_map_reindex_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_block_subobject_iff] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, mem_block_subobject_iff.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem block_map_right_projection {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (block_subobject G (a + i)).map (right_block_projection κ a b) = block_subobject ((block_subobject G a).map (right_block_projection κ a b)) i := by
  refine int_102.Sub.ext fun y => ?_
  rw [right_block_projection, int_102.Sub.mem_map_reindex_iff, mem_block_subobject_iff, int_102.Sub.mem_map_reindex_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_block_subobject_iff] at hx
    refine ⟨⟨x, mem_block_subobject_iff.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [mem_block_subobject_iff] at hx
    refine ⟨x, mem_block_subobject_iff.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem selection_height_le {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.GeneratedSublattice S)
    {f : κ' → ι} (hf : Function.Injective f) : d.rational_matrix_weight_1 S (Ari_102.complexity_select_option ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have h_loc_21243 : (Ari_102.complexity_select_option ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      cast_int_matrix ℚ (left_projection_matrix κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, Ari_102.complexity_select_option,
      cast_int_matrix, Matrix.map_apply, left_projection_matrix]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.matrix_weight_reindex e.symm (Equiv.refl κ') hS (Ari_102.complexity_select_option ℚ f)
  rw [h_loc_21243, d.density_cast_int_matrix (DenseRationalPlaceSystem.generated_sublattice_map_2 (reindexing_matrix ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := has_hilbert_growth.projection_height_le_card_mul_log_two d (DenseRationalPlaceSystem.generated_sublattice_map_2 (reindexing_matrix ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem block_weight_split_le {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.GeneratedSublattice G) :
    subspace_measure d G = d.rational_matrix_weight_1 G (block_projection_matrix_2 κ a b) + subspace_measure d (G.map (block_projection_matrix_2 κ a b)) +
      d.rational_matrix_weight_1 (block_subobject G a) (right_block_projection κ a b) + subspace_measure d ((block_subobject G a).map (right_block_projection κ a b)) := by
  have hw := generated_sublattice_block hG
  have h1 : ∀ j : Fin a, d.rational_matrix_weight_1 (block_subobject G (Fin.castAdd b j : ℕ)) (block_projection_matrix_1 (κ := κ) (Fin.castAdd b j)) =
      d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_2 κ a b) - d.rational_matrix_weight_1 (block_subobject G ((j : ℕ) + 1)) (block_projection_matrix_2 κ a b) +
        d.rational_matrix_weight_1 (block_subobject (G.map (block_projection_matrix_2 κ a b)) j) (block_projection_matrix_1 (κ := κ) j) := by
    intro j
    have hm : block_projection_matrix_1 (κ := κ) (Fin.castAdd b j) = block_projection_matrix_1 (κ := κ) j * block_projection_matrix_2 κ a b := by
      rw [fin_matrix_coordinate, fin_matrix_coordinate, block_projection_matrix_2, Ari_102.selection_matrix_mul_1]
      rfl
    have hk := block_subobject_inf G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.rational_matrix_weight_comp (hw j) (block_projection_matrix_1 (κ := κ) j) (block_projection_matrix_2 κ a b)
    rw [← hm, hk, block_subobject_map G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.rational_matrix_weight_1 (block_subobject G (Fin.natAdd a i : ℕ)) (block_projection_matrix_1 (κ := κ) (Fin.natAdd a i)) =
      d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b) - d.rational_matrix_weight_1 (block_subobject G (a + i + 1)) (right_block_projection κ a b) +
        d.rational_matrix_weight_1 (block_subobject ((block_subobject G a).map (right_block_projection κ a b)) i) (block_projection_matrix_1 (κ := κ) i) := by
    intro i
    have hm : block_projection_matrix_1 (κ := κ) (Fin.natAdd a i) = block_projection_matrix_1 (κ := κ) i * right_block_projection κ a b := by
      rw [fin_matrix_coordinate, fin_matrix_coordinate, right_block_projection, Ari_102.selection_matrix_mul_1]
      rfl
    have hk := block_subobject_inf G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.rational_matrix_weight_comp (hw (a + i)) (block_projection_matrix_1 (κ := κ) i) (right_block_projection κ a b)
    rw [← hm, hk, block_map_right_projection G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_2 κ a b) -
      d.rational_matrix_weight_1 (block_subobject G ((j : ℕ) + 1)) (block_projection_matrix_2 κ a b)) = d.rational_matrix_weight_1 G (block_projection_matrix_2 κ a b) := by
    have hu : ∑ j : Fin a, (d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_2 κ a b) -
        d.rational_matrix_weight_1 (block_subobject G ((j : ℕ) + 1)) (block_projection_matrix_2 κ a b)) = ∑ j ∈ Finset.range a,
          (d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_2 κ a b) - d.rational_matrix_weight_1 (block_subobject G (j + 1)) (block_projection_matrix_2 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_2 κ a b) -
        d.rational_matrix_weight_1 (block_subobject G (j + 1)) (block_projection_matrix_2 κ a b)) a
    have h0 : d.rational_matrix_weight_1 (block_subobject G a) (block_projection_matrix_2 κ a b) = 0 :=
      d.matrix_log_eq_zero_of_map_bot (hw a) (by rw [block_subobject_map G le_rfl, block_subobject_end])
    rw [hu, Finset.sum_range_sub', block_subobject_zero, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b) -
      d.rational_matrix_weight_1 (block_subobject G (a + i + 1)) (right_block_projection κ a b)) = d.rational_matrix_weight_1 (block_subobject G a) (right_block_projection κ a b) := by
    have hu : ∑ i : Fin b, (d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b) -
        d.rational_matrix_weight_1 (block_subobject G (a + i + 1)) (right_block_projection κ a b)) = ∑ i ∈ Finset.range b,
          (d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b) - d.rational_matrix_weight_1 (block_subobject G (a + i + 1)) (right_block_projection κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b) -
        d.rational_matrix_weight_1 (block_subobject G (a + i + 1)) (right_block_projection κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b) -
        d.rational_matrix_weight_1 (block_subobject G (a + i + 1)) (right_block_projection κ a b)) =
          d.rational_matrix_weight_1 (block_subobject G a) (right_block_projection κ a b) - d.rational_matrix_weight_1 (block_subobject G (a + b)) (right_block_projection κ a b) :=
      Finset.sum_range_sub' (fun i => d.rational_matrix_weight_1 (block_subobject G (a + i)) (right_block_projection κ a b)) b
    have h0 : d.rational_matrix_weight_1 (block_subobject G (a + b)) (right_block_projection κ a b) = 0 := by
      rw [block_subobject_end]
      exact d.matrix_log_eq_zero_of_map_bot DenseRationalPlaceSystem.generated_sublattice_bot_1 (int_102.Sub.map_bot_1 _)
    rw [hu, hs, h0, sub_zero]
  unfold subspace_measure
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem generated_lattice_weight_le : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.GeneratedSublattice G →
    subspace_measure d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [subspace_measure]
    · have h := selection_height_le d (generated_sublattice_block          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← fin_matrix_coordinate] at h
      simp only [subspace_measure, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, nonvanishing_on_closed_ball_of_frequently⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have h_le_8713 : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.rational_matrix_weight_1 G (block_projection_matrix_2 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := selection_height_le d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_le_8713] at this
    have hQ : d.rational_matrix_weight_1 (block_subobject G a) (right_block_projection κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := selection_height_le d (generated_sublattice_block hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_le_8713] at this
    have h1 := ih a ha (G.map (block_projection_matrix_2 κ a b)) (DenseRationalPlaceSystem.generated_sublattice_map_2 _ hG)
    have h2 := ih b hb ((block_subobject G a).map (right_block_projection κ a b)) (DenseRationalPlaceSystem.generated_sublattice_map_2 _ (generated_sublattice_block hG a))
    have h_le_3912 : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [block_weight_split_le d hG, nonvanishing_on_closed_ball_of_frequently]
    push_cast at hP hQ ⊢
    linarith

end MatrixSubmodules_6

theorem degree_defect_eq_sub_sum {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.GeneratedSublattice G) :
    subspace_measure d G = d.deg G - ∑ j : Fin m, d.deg ((block_subobject G j).map (block_projection_matrix_1 (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (block_subobject G j) (block_projection_matrix_1 (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (block_subobject G j) (block_projection_matrix_1 (κ := κ) j) =
      d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_1 (κ := κ) j) - d.deg (block_subobject G j) +
        d.deg (block_subobject G ((j : ℕ) + 1)) + d.deg ((block_subobject G j).map (block_projection_matrix_1 (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [MatrixSubmodules_6.block_subobject_inf]
  have valuation_sub_le_of_successive_bounds : ∑ j : Fin m, (d.deg (block_subobject G j) - d.deg (block_subobject G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (block_subobject G j) - d.deg (block_subobject G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (block_subobject G j) - d.deg (block_subobject G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (block_subobject G j) - d.deg (block_subobject G (j + 1))) m
    rw [hu, Finset.sum_range_sub', MatrixSubmodules_6.block_subobject_zero, MatrixSubmodules_6.block_subobject_end, d.degree_bound_of_coordinates_mem, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at valuation_sub_le_of_successive_bounds ⊢
  unfold subspace_measure
  linarith

theorem exists_lattice_weight_bound : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.GeneratedSublattice G →
      subspace_measure d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => MatrixSubmodules_6.generated_lattice_weight_le d m G hG⟩

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
