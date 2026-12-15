module

public import P.CompactChartDensityGluing_M69642
public import P.DisjointAverageNormDistBounds_M28661
public import P.MemCoordinateProductIff_M17767
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

open Polynomial in
def drop_coordinates {A : DenseRationalPlaceSystem} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  int_102.Sub.exi_108 (cast_int_matrix ℚ (weighted_atlas_transform.rectangular_polynomial_matrix (X ^ q : ℤ[X]) (r - q) r)) G

def submodule_value_eq_limit {A : DenseRationalPlaceSystem} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (weighted_atlas_transform.exists_geometric_bound_of_generators ℤ (r - i) 0) (drop_coordinates i G)

variable {A : DenseRationalPlaceSystem}

def extend_masked_coordinates (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem monomial_matrix_eq_masked_extension (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (weighted_atlas_transform.rectangular_polynomial_matrix (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = extend_masked_coordinates q x := by
  funext j
  rw [Ari_102.binary_map_apply_eq_sum]
  simp only [cast_int_matrix, Matrix.map_apply, weighted_atlas_transform.rectangular_polynomial_matrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold extend_masked_coordinates
  split_ifs with h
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

theorem zero_matrix_action_eq_first_coordinate {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (weighted_atlas_transform.exists_geometric_bound_of_generators ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [Ari_102.binary_map_apply_eq_sum]
  simp only [cast_int_matrix, Matrix.map_apply, weighted_atlas_transform.exists_geometric_bound_of_generators]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem mem_drop_coordinates_iff {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (drop_coordinates q G).1 ↔ extend_masked_coordinates q x ∈ G.1 := by
  unfold drop_coordinates
  rw [int_102.Sub.mem_matrix_preimage_iff, monomial_matrix_eq_masked_extension]

theorem mem_coordinate_image_iff_2 {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (submodule_value_eq_limit i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold submodule_value_eq_limit DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix
  rw [int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_drop_coordinates_iff] at hx
    refine ⟨extend_masked_coordinates i x, hx, fun j hj => ?_, ?_⟩
    · simp [extend_masked_coordinates, not_le.mpr hj]
    · rw [zero_matrix_action_eq_first_coordinate (by omega)]
      simp [extend_masked_coordinates]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [mem_drop_coordinates_iff]
      convert hg using 1
      funext j
      unfold extend_masked_coordinates
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [zero_matrix_action_eq_first_coordinate (by omega)]
      funext u
      simpa using hc

def fin_sum_sub_equiv (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem fin_sum_sub_equiv_inl {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    fin_sum_sub_equiv a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [fin_sum_sub_equiv]

theorem fin_sum_sub_equiv_inr {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    fin_sum_sub_equiv a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [fin_sum_sub_equiv]

theorem fin_sum_symm_of_lt {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (fin_sum_sub_equiv a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, fin_sum_sub_equiv_inl]

theorem inr_matrix_drop_coordinates {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    DenseRationalPlaceSystem.flat (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r h).symm G) = drop_coordinates a G := by
  refine DenseRationalPlaceSystem.HasComplexityBound.subobject_ext fun x => ?_
  rw [DenseRationalPlaceSystem.HasComplexityBound.mem_right_pullback_iff, DenseRationalPlaceSystem.HasComplexityBound.mem_reindex_iff, mem_drop_coordinates_iff]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (fin_sum_sub_equiv a r h).symm) = extend_masked_coordinates a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (fin_sum_sub_equiv a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [fin_sum_sub_equiv_inl, extend_masked_coordinates]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [fin_sum_sub_equiv_inr, extend_masked_coordinates]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem inr_matrix_submodule_value {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    submodule_value_eq_limit i (DenseRationalPlaceSystem.height_bound_of_log_estimate (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r h).symm G)) = submodule_value_eq_limit i G := by
  refine DenseRationalPlaceSystem.HasComplexityBound.subobject_ext fun c => ?_
  rw [mem_coordinate_image_iff_2 hi, mem_coordinate_image_iff_2 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [DenseRationalPlaceSystem.HasComplexityBound.mem_left_projection_iff] at hg
    obtain ⟨z, hz⟩ := hg
    rw [DenseRationalPlaceSystem.HasComplexityBound.mem_reindex_iff] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, fin_sum_symm_of_lt h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_symm_of_lt h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ fin_sum_sub_equiv a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [DenseRationalPlaceSystem.HasComplexityBound.mem_left_projection_iff]
      refine ⟨g ∘ fin_sum_sub_equiv a r h ∘ Sum.inr, ?_⟩
      rw [DenseRationalPlaceSystem.HasComplexityBound.mem_reindex_iff]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (fin_sum_sub_equiv a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, fin_sum_sub_equiv_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_sub_equiv_inl]
      exact hc

theorem coordinate_drop {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    submodule_value_eq_limit j (drop_coordinates a G) = submodule_value_eq_limit (a + j) G := by
  refine DenseRationalPlaceSystem.HasComplexityBound.subobject_ext fun c => ?_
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

theorem coordinate_zero_eq_reindex (G : A.M.Sub (Fin 1)) : submodule_value_eq_limit 0 G = DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes finOneEquiv G := by
  refine DenseRationalPlaceSystem.HasComplexityBound.subobject_ext fun c => ?_
  rw [mem_coordinate_image_iff_2 (by norm_num), DenseRationalPlaceSystem.HasComplexityBound.mem_reindex_iff]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem local_component_lifting_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.local_component_lifting t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem sum_degree_ge_clog {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.GeneratedSublattice G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (submodule_value_eq_limit i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [coordinate_zero_eq_reindex, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have ball_subset_of_local_bounds : a ≤ r := by omega
    have harnack_imaginary_part : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.GeneratedSublattice (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm G) := DenseRationalPlaceSystem.generated_sublattice_map_2 _ hG
    have exists_weighted_homogeneous_monic_relation : d.deg (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm G) = d.deg G := d.reindex _ _ hG
    have h_loc_11894 := d.cut _ hG'
    have h_loc_6126 := local_component_lifting_nonneg (A := A) (left_projection_matrix (Fin a) (Fin (r - a))) (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' ball_subset_of_local_bounds]
    rw [inr_matrix_drop_coordinates, exists_weighted_homogeneous_monic_relation, hcard] at h_loc_11894
    have h1 := ih a harnack_imaginary_part (G := DenseRationalPlaceSystem.height_bound_of_log_estimate (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm G))
      (DenseRationalPlaceSystem.generated_sublattice_map_2 (cast_int_matrix ℚ (left_projection_matrix (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := drop_coordinates a G) (DenseRationalPlaceSystem.generated_sublattice_comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (submodule_value_eq_limit i (DenseRationalPlaceSystem.height_bound_of_log_estimate (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv a r ball_subset_of_local_bounds).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (submodule_value_eq_limit i G) :=
      Finset.sum_congr rfl fun i hi => by rw [inr_matrix_submodule_value ball_subset_of_local_bounds (Finset.mem_range.1 hi)]
    have det_eq_weight_two_minor : ∑ j ∈ Finset.range (r - a), d.deg (submodule_value_eq_limit j (drop_coordinates a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (submodule_value_eq_limit (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [coordinate_drop ball_subset_of_local_bounds (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (submodule_value_eq_limit i G)) a (r - a)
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

theorem degree_le_sum_coordinate_degrees {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.GeneratedSublattice G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (submodule_value_eq_limit i G) + d.deg (drop_coordinates q G) := by
  have hG' : A.GeneratedSublattice (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv q r hq).symm G) := DenseRationalPlaceSystem.generated_sublattice_map_2 _ hG
  have exists_weighted_homogeneous_monic_relation : d.deg (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have h_loc_11894 := d.cut _ hG'
  have h_loc_6126 := local_component_lifting_nonneg (A := A) (left_projection_matrix (Fin q) (Fin (r - q))) (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [inr_matrix_drop_coordinates, exists_weighted_homogeneous_monic_relation, hcard] at h_loc_11894
  have h1 := sum_degree_ge_clog d (DenseRationalPlaceSystem.generated_sublattice_map_2 (cast_int_matrix ℚ (left_projection_matrix (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (submodule_value_eq_limit i (DenseRationalPlaceSystem.height_bound_of_log_estimate (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (fin_sum_sub_equiv q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (submodule_value_eq_limit i G) :=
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

end com_125
