module
public import P.SubmoduleValueEqLimit_M62837

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

namespace MaskedCoefficients

def extend_masked_coordinates (h : MaskedCoefficientBounds L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem monomial_matrix_eq_masked_extension (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    Ari_102.arithmeticAction_1 h.W.M.W (toF (𝔽 := L) (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ q : (𝓞 L)[X]) (r - q) r)) x = extend_masked_coordinates h q x := by
  funext j
  rw [Ari_102.binary_map_apply_eq_sum]
  simp only [toF, Matrix.map_apply, weighted_atlas_transform.rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold extend_masked_coordinates
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem zero_matrix_action_eq_first_coordinate {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    Ari_102.arithmeticAction_1 h.W.M.W (toF (𝔽 := L) (weighted_atlas_transform.exists_geometric_bound_of_generators (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [Ari_102.binary_map_apply_eq_sum]
  simp only [toF, Matrix.map_apply, weighted_atlas_transform.exists_geometric_bound_of_generators]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem mem_drop_coordinates_iff {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (drop_coordinates h q G).1 ↔ extend_masked_coordinates h q x ∈ G.1 := by
  unfold drop_coordinates
  rw [int_102.Sub.mem_matrix_preimage_iff, monomial_matrix_eq_masked_extension]

theorem mem_coordinate_image_iff_2 {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (submodule_value_eq_limit h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold submodule_value_eq_limit
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_drop_coordinates_iff] at hx
    refine ⟨extend_masked_coordinates h i x, hx, fun j hj => ?_, ?_⟩
    · simp [extend_masked_coordinates, not_le.mpr hj]
    · rw [zero_matrix_action_eq_first_coordinate (by omega)]
      simp [extend_masked_coordinates]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [mem_drop_coordinates_iff]
      convert hg using 1
      funext j
      unfold extend_masked_coordinates
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [zero_matrix_action_eq_first_coordinate (by omega)]
      funext u
      simpa using hc

theorem permutation_matrix_action {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    Ari_102.arithmeticAction_1 h.W.M.W (reindexing_matrix L σ) x = x ∘ σ.symm := by
  funext k'
  rw [Ari_102.binary_map_apply_eq_sum, Finset.sum_eq_single (σ.symm k')]
  · simp [reindexing_matrix]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [reindexing_matrix, this]
  · simp

theorem mem_reindex_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (reindexing_matrix L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [permutation_matrix_action]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [permutation_matrix_action]
    funext k'
    simp

theorem right_inclusion_matrix_action {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    Ari_102.arithmeticAction_1 h.W.M.W ((inr_matrix κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [Ari_102.binary_map_apply_eq_sum]
  rcases j with i | k'
  · simp [inr_matrix]
  · simp [inr_matrix]

theorem projection_action_eq_comp_inl {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    Ari_102.arithmeticAction_1 h.W.M.W ((left_projection_matrix κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [Ari_102.binary_map_apply_eq_sum, Fintype.sum_sum_type]
  simp [left_projection_matrix]

theorem mem_right_pullback_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.exi_108 ((inr_matrix κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [int_102.Sub.mem_matrix_preimage_iff, right_inclusion_matrix_action]

theorem mem_left_projection_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((left_projection_matrix κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [projection_action_eq_comp_inl, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [projection_action_eq_comp_inl]; rfl⟩

def fin_sum_sub_equiv (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem fin_sum_sub_equiv_inl {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    fin_sum_sub_equiv a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [fin_sum_sub_equiv]

theorem fin_sum_sub_equiv_inr {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    fin_sum_sub_equiv a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [fin_sum_sub_equiv]

theorem fin_sum_symm_of_lt {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (fin_sum_sub_equiv a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, fin_sum_sub_equiv_inl]

theorem inr_matrix_drop_coordinates {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (reindexing_matrix L (fin_sum_sub_equiv a r ha).symm)).exi_108 ((inr_matrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      drop_coordinates h a G := by
  refine int_102.Sub.ext fun x => ?_
  rw [mem_right_pullback_iff, mem_reindex_iff, mem_drop_coordinates_iff]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (fin_sum_sub_equiv a r ha).symm) = extend_masked_coordinates h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (fin_sum_sub_equiv a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [fin_sum_sub_equiv_inl, extend_masked_coordinates]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [fin_sum_sub_equiv_inr, extend_masked_coordinates]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem inr_matrix_submodule_value {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    submodule_value_eq_limit h i ((G.map (reindexing_matrix L (fin_sum_sub_equiv a r ha).symm)).map ((left_projection_matrix (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = submodule_value_eq_limit h i G := by
  refine int_102.Sub.ext fun c => ?_
  rw [mem_coordinate_image_iff_2 hi, mem_coordinate_image_iff_2 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [mem_left_projection_iff] at hg
    obtain ⟨z, hz⟩ := hg
    rw [mem_reindex_iff] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, fin_sum_symm_of_lt ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_symm_of_lt ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ fin_sum_sub_equiv a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [mem_left_projection_iff]
      refine ⟨g ∘ fin_sum_sub_equiv a r ha ∘ Sum.inr, ?_⟩
      rw [mem_reindex_iff]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (fin_sum_sub_equiv a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, fin_sum_sub_equiv_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_sub_equiv_inl]
      exact hc

theorem coordinate_drop {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    submodule_value_eq_limit h j (drop_coordinates h a G) = submodule_value_eq_limit h (a + j) G := by
  refine int_102.Sub.ext fun c => ?_
  rw [mem_coordinate_image_iff_2 hj, mem_coordinate_image_iff_2 (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [mem_drop_coordinates_iff] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold extend_masked_coordinates
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold extend_masked_coordinates
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [mem_drop_coordinates_iff]
      convert hg using 1
      funext t
      unfold extend_masked_coordinates
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem coordinate_zero_eq_reindex (G : h.W.M.Sub (Fin 1)) : submodule_value_eq_limit h 0 G = G.map (reindexing_matrix L finOneEquiv) := by
  refine int_102.Sub.ext fun c => ?_
  rw [mem_coordinate_image_iff_2 (by norm_num), mem_reindex_iff]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem statistic_le_inr_statistic_add_error {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.GeneratedSublattice S) :
    h.finite_model_statistic S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.finite_model_statistic (S.exi_108 ((inr_matrix κ κ').map (Int.castRingHom L))) +
        h.finite_model_statistic (S.map ((left_projection_matrix κ κ').map (Int.castRingHom L))) := by
  have hc := h.corrected_statistic_le_inr_statistic_add_error S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.finite_model_statistic S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.finite_model_statistic S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem log_le_sum_statistics {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.GeneratedSublattice G) :
    h.finite_model_statistic G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.finite_model_statistic (submodule_value_eq_limit h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.sublattice_weight_nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [coordinate_zero_eq_reindex, h.statistic_reindex _ _            hG]
  · set a := (r + 1) / 2 with ha
    have ball_subset_of_local_bounds : a ≤ r := by omega
    have harnack_imaginary_part : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.GeneratedSublattice (G.map (reindexing_matrix L (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm)) := int_102.GeneratedSublattice.map _ hG
    have exists_weighted_homogeneous_monic_relation : h.finite_model_statistic (G.map (reindexing_matrix L (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm)) = h.finite_model_statistic G := h.statistic_reindex _ _ hG
    have h_loc_11894 := statistic_le_inr_statistic_add_error _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' ball_subset_of_local_bounds]
    rw [inr_matrix_drop_coordinates, exists_weighted_homogeneous_monic_relation, hcard] at h_loc_11894
    have h1 := ih a harnack_imaginary_part (G := (G.map (reindexing_matrix L (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm)).map
      ((left_projection_matrix (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (int_102.GeneratedSublattice.map _ hG')
    have h2 := ih (r - a) hb1 (G := drop_coordinates h a G) (int_102.GeneratedSublattice.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.finite_model_statistic (submodule_value_eq_limit h i ((G.map (reindexing_matrix L (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm)).map
        ((left_projection_matrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.finite_model_statistic (submodule_value_eq_limit h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [inr_matrix_submodule_value ball_subset_of_local_bounds (Finset.mem_range.1 hi)]
    have det_eq_weight_two_minor : ∑ j ∈ Finset.range (r - a), h.finite_model_statistic (submodule_value_eq_limit h j (drop_coordinates h a G)) =
        ∑ j ∈ Finset.range (r - a), h.finite_model_statistic (submodule_value_eq_limit h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [coordinate_drop ball_subset_of_local_bounds (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.finite_model_statistic (submodule_value_eq_limit h i G)) a (r - a)
    rw [Nat.add_sub_cancel' ball_subset_of_local_bounds] at hsplit
    rw [hs1] at h1
    rw [det_eq_weight_two_minor] at h2
    rw [hsplit]
    have h_loc_332 : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have h_le_3912 : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_loc_18372 : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub ball_subset_of_local_bounds]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast h_le_3912
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [h_loc_332]
      push_cast
      rw [h_loc_18372]
      ring
    linarith

end MaskedCoefficients

open MaskedCoefficients in
theorem finite_model_statistic_add : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.GeneratedSublattice G →
    h.finite_model_statistic G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.finite_model_statistic (submodule_value_eq_limit h i G) + h.finite_model_statistic (drop_coordinates h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.GeneratedSublattice (G.map (reindexing_matrix L (fin_sum_sub_equiv q r hq).symm)) := int_102.GeneratedSublattice.map _ hG
  have exists_weighted_homogeneous_monic_relation : h.finite_model_statistic (G.map (reindexing_matrix L (fin_sum_sub_equiv q r hq).symm)) = h.finite_model_statistic G := h.statistic_reindex _ _ hG
  have h_loc_11894 := statistic_le_inr_statistic_add_error _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [inr_matrix_drop_coordinates, exists_weighted_homogeneous_monic_relation, hcard] at h_loc_11894
  have h1 := log_le_sum_statistics (int_102.GeneratedSublattice.map ((left_projection_matrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.finite_model_statistic (submodule_value_eq_limit h i ((G.map (reindexing_matrix L (fin_sum_sub_equiv q r hq).symm)).map
      ((left_projection_matrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.finite_model_statistic (submodule_value_eq_limit h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [inr_matrix_submodule_value hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_332 : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have h_loc_23187 : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr h_loc_332 h_loc_23187 (Nat.cast_nonneg _)) hL.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end ArithmeticMeasures
end com_125.Field
