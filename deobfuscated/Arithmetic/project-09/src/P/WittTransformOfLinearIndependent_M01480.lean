module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open Matrix
section
variable {A : Type} [CommRing A]
def special_linear_element (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def elementary_sl_matrix (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def diagonal_unit (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem special_linear_det_eq_one (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem special_linear_ext_1 {g k : SpecialLinearGroup (Fin 2) A} (h_loc_19828 : g 0 0 = k 0 0) (hei_103 : g 0 1 = k 0 1)
    (hlo_156 : g 1 0 = k 1 0) (h_loc_5274 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem special_linear_mul_entry (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem special_linear_entry_zero_zero (α : A) : special_linear_element α 0 0 = 1 := rfl
@[simp] private theorem special_linear_entry_zero_one (α : A) : special_linear_element α 0 1 = 0 := rfl
@[simp] private theorem special_linear_lower_left (α : A) : special_linear_element α 1 0 = α := rfl
@[simp] private theorem special_linear_lower_right (α : A) : special_linear_element α 1 1 = 1 := rfl
@[simp] private theorem elementary_sl_top_left (β : A) : elementary_sl_matrix β 0 0 = 1 := rfl
@[simp] private theorem elementary_sl_top_right (β : A) : elementary_sl_matrix β 0 1 = β := rfl
@[simp] private theorem elementary_lower_left (β : A) : elementary_sl_matrix β 1 0 = 0 := rfl
@[simp] private theorem elementary_sl_bottom_right (β : A) : elementary_sl_matrix β 1 1 = 1 := rfl
@[simp] private theorem diagonal_unit_top_left (t : Aˣ) : diagonal_unit t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem diagonal_unit_top_right (t : Aˣ) : diagonal_unit t 0 1 = 0 := rfl
@[simp] private theorem diagonal_unit_bottom_left (t : Aˣ) : diagonal_unit t 1 0 = 0 := rfl
@[simp] private theorem diagonal_unit_bottom_right (t : Aˣ) : diagonal_unit t 1 1 = t := rfl

private theorem elementary_matrix_factorization (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = elementary_sl_matrix ((g 0 0 - 1) * c') * special_linear_element (g 1 0) * elementary_sl_matrix ((g 1 1 - 1) * c') := by
  have hd := special_linear_det_eq_one g
  apply special_linear_ext_1 <;> simp only [special_linear_mul_entry, special_linear_entry_zero_zero, special_linear_entry_zero_one, special_linear_lower_left, special_linear_lower_right, elementary_sl_top_left, elementary_sl_top_right,
    elementary_lower_left, elementary_sl_bottom_right]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem special_linear_generators_closure [IsLocalRing A] :
    Subgroup.closure (Set.range (special_linear_element (A := A)) ∪ Set.range elementary_sl_matrix) = ⊤ := by
  set H := Subgroup.closure (Set.range (special_linear_element (A := A)) ∪ Set.range elementary_sl_matrix)
  have hl : ∀ α : A, special_linear_element α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, elementary_sl_matrix β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [elementary_matrix_factorization g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination special_linear_det_eq_one g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : special_linear_element ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (special_linear_element ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [special_linear_mul_entry, special_linear_lower_left, special_linear_lower_right]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem upper_triangular_sl_factorization (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diagonal_unit t * elementary_sl_matrix β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination special_linear_det_eq_one g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply special_linear_ext_1 <;> simp only [special_linear_mul_entry, diagonal_unit_top_left, diagonal_unit_top_right, diagonal_unit_bottom_left, diagonal_unit_bottom_right, elementary_sl_top_left, elementary_sl_top_right,
    elementary_lower_left, elementary_sl_bottom_right, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def exists_uniform_distance_coefficient {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem special_linear_element_bound {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 0 0 = 0 ∧ exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 0 1 = -t⁻¹ ∧
      exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 1 0 = t ∧ exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 1 1 = 0 := by
  simp only [exists_uniform_distance_coefficient, special_linear_mul_entry, special_linear_entry_zero_zero, special_linear_entry_zero_one, special_linear_lower_left, special_linear_lower_right, elementary_sl_top_left, elementary_sl_top_right,
    elementary_lower_left, elementary_sl_bottom_right]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem inverse_quotient_torus_formula (t : Fˣ) :
    exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t * (exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1)⁻¹ = diagonal_unit t := by
  obtain ⟨h_ne_zero_354, h_lt_695, t10, t11⟩ := special_linear_element_bound t.ne_zero
  obtain ⟨h_arg_9847, h_loc_2786, h_loc_22824, h_arg_8618⟩ := special_linear_element_bound (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply special_linear_ext_1 <;> simp [special_linear_mul_entry, h_ne_zero_354, h_lt_695, t10, t11, h_arg_9847, h_loc_2786, h_loc_22824, h_arg_8618]

private theorem weyl_element_matrix (a : F) :
    exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1 * elementary_sl_matrix (-a) = special_linear_element a * exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1 := by
  obtain ⟨h_arg_9847, h_loc_2786, h_loc_22824, h_arg_8618⟩ := special_linear_element_bound (one_ne_zero (α := F))
  apply special_linear_ext_1 <;> simp [special_linear_mul_entry, h_arg_9847, h_loc_2786, h_loc_22824, h_arg_8618]
end

private structure RankOneRootRelations {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  map_add_eq_mul_2 : ∀ a b, u (a + b) = u a * u b
  map_add_1 : ∀ a b, v (a + b) = v a * v b
  weyl_mul_root : ∀ t ≠ 0, ∀ a, exists_uniform_distance_coefficient u v t * u a = v (-a / t ^ 2) * exists_uniform_distance_coefficient u v t
  weyl_mul_lower : ∀ t ≠ 0, ∀ b, exists_uniform_distance_coefficient u v t * v b = u (-(t ^ 2 * b)) * exists_uniform_distance_coefficient u v t
  normalized_mul : ∀ s ≠ 0, ∀ t ≠ 0, exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v t * (exists_uniform_distance_coefficient u v 1)⁻¹) =
    exists_uniform_distance_coefficient u v (s * t) * (exists_uniform_distance_coefficient u v 1)⁻¹

private def witt_transform_of_linear_independent {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := exists_uniform_distance_coefficient u v t * (exists_uniform_distance_coefficient u v 1)⁻¹

private def special_linear_word {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then witt_transform_of_linear_independent u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * exists_uniform_distance_coefficient u v (g 1 0) * v (g 1 1 / g 1 0)

namespace RankOneRootRelations
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem mul_bad_place_weight_le_height (R : RankOneRootRelations u v) : u 0 = 1 := by
  have h := R.map_add_eq_mul_2 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem root_relation_zero_eq_one (R : RankOneRootRelations u v) : v 0 = 1 := by
  have h := R.map_add_1 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem root_neg_eq_inv (R : RankOneRootRelations u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.map_add_eq_mul_2, neg_add_cancel, R.mul_bad_place_weight_le_height]

private theorem negative_root_neg_eq_inv (R : RankOneRootRelations u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.map_add_1, neg_add_cancel, R.root_relation_zero_eq_one]

private theorem weyl_neg_eq_inv (R : RankOneRootRelations u v) (t : F) : exists_uniform_distance_coefficient u v (-t) = (exists_uniform_distance_coefficient u v t)⁻¹ := by
  simp only [exists_uniform_distance_coefficient, inv_neg, R.root_neg_eq_inv, R.negative_root_neg_eq_inv, _root_.mul_inv_rev, mul_assoc]

private theorem weyl_eq_opposite_product (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) : exists_uniform_distance_coefficient u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_mul_root t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc exists_uniform_distance_coefficient u v t = exists_uniform_distance_coefficient u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * exists_uniform_distance_coefficient u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [exists_uniform_distance_coefficient]; group

private theorem mul_vec_eq_derivative_sum (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * exists_uniform_distance_coefficient u v t * v t⁻¹ := by
  rw [R.weyl_eq_opposite_product ht, R.negative_root_neg_eq_inv]
  group

private theorem weyl_one_mul_positive_root (R : RankOneRootRelations u v) (a : F) : exists_uniform_distance_coefficient u v 1 * u a = v (-a) * exists_uniform_distance_coefficient u v 1 := by
  simpa using R.weyl_mul_root 1 one_ne_zero a

private theorem weyl_intertwines_unipotents (R : RankOneRootRelations u v) (b : F) : exists_uniform_distance_coefficient u v 1 * v b = u (-b) * exists_uniform_distance_coefficient u v 1 := by
  simpa using R.weyl_mul_lower 1 one_ne_zero b

private theorem negative_root_mul_torus (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * witt_transform_of_linear_independent u v t = witt_transform_of_linear_independent u v t * v (β * t ^ 2) := by
  have h₁ := R.weyl_mul_root t ht (-(β * t ^ 2))
  have h₂ := R.weyl_one_mul_positive_root (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * witt_transform_of_linear_independent u v t = exists_uniform_distance_coefficient u v t * u (-(β * t ^ 2)) * (exists_uniform_distance_coefficient u v 1)⁻¹ := by rw [h₁, witt_transform_of_linear_independent, mul_assoc]
    _ = witt_transform_of_linear_independent u v t * (exists_uniform_distance_coefficient u v 1 * u (-(β * t ^ 2))) * (exists_uniform_distance_coefficient u v 1)⁻¹ := by rw [witt_transform_of_linear_independent]; group
    _ = witt_transform_of_linear_independent u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem weyl_form_eq_coefficient_inv (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v 1 * witt_transform_of_linear_independent u v t = exists_uniform_distance_coefficient u v t⁻¹ := by
  have hu := R.weyl_one_mul_positive_root t
  have wed_100 := R.weyl_intertwines_unipotents (-t⁻¹)
  rw [neg_neg] at wed_100
  rw [R.weyl_eq_opposite_product (inv_ne_zero ht), inv_inv, witt_transform_of_linear_independent, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc exists_uniform_distance_coefficient u v 1 * exists_uniform_distance_coefficient u v t = exists_uniform_distance_coefficient u v 1 * u t * v (-t⁻¹) * u t := by simp only [exists_uniform_distance_coefficient, mul_assoc]
    _ = v (-t) * (exists_uniform_distance_coefficient u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (exists_uniform_distance_coefficient u v 1 * u t) := by rw [wed_100]; group
    _ = v (-t) * u t⁻¹ * v (-t) * exists_uniform_distance_coefficient u v 1 := by rw [hu]; group

private theorem witt_transform_mul (R : RankOneRootRelations u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v s * witt_transform_of_linear_independent u v t = exists_uniform_distance_coefficient u v (s * t⁻¹) := by
  have h := R.normalized_mul s hs t⁻¹ (inv_ne_zero ht)
  calc exists_uniform_distance_coefficient u v s * witt_transform_of_linear_independent u v t = exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v 1 * witt_transform_of_linear_independent u v t) := by group
    _ = exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v t⁻¹ * (exists_uniform_distance_coefficient u v 1)⁻¹) * exists_uniform_distance_coefficient u v 1 := by
      rw [R.weyl_form_eq_coefficient_inv ht]; group
    _ = exists_uniform_distance_coefficient u v (s * t⁻¹) := by rw [h]; group

private theorem weyl_one_mul_weyl (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v 1 * exists_uniform_distance_coefficient u v t = witt_transform_of_linear_independent u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h_loc_7539 : exists_uniform_distance_coefficient u v (-1) = (exists_uniform_distance_coefficient u v 1)⁻¹ := R.weyl_neg_eq_inv 1
  have h_loc_2432 := R.normalized_mul (-1) hneg (-1) hneg
  rw [h_loc_7539, neg_mul_neg, one_mul, mul_inv_cancel] at h_loc_2432
  have height_bound_prod := R.normalized_mul t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [h_loc_7539, mul_neg_one] at height_bound_prod
  calc exists_uniform_distance_coefficient u v 1 * exists_uniform_distance_coefficient u v t = exists_uniform_distance_coefficient u v 1 * witt_transform_of_linear_independent u v t * exists_uniform_distance_coefficient u v 1 * 1 := by rw [witt_transform_of_linear_independent]; group
    _ = exists_uniform_distance_coefficient u v t⁻¹ * exists_uniform_distance_coefficient u v 1 *
        ((exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v 1)⁻¹ * ((exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v 1)⁻¹)) := by
      rw [R.weyl_form_eq_coefficient_inv ht, h_loc_2432]
    _ = witt_transform_of_linear_independent u v (-t⁻¹) := by rw [witt_transform_of_linear_independent, ← height_bound_prod]; group

private theorem witt_transform_factorization {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    special_linear_word u v g = witt_transform_of_linear_independent u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem linear_word_factorization {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    special_linear_word u v g = v (g 0 0 / g 1 0) * exists_uniform_distance_coefficient u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem special_linear_word_elementary (b : F) : special_linear_word u v (elementary_sl_matrix b) = v b := by
  rw [witt_transform_factorization (elementary_lower_left b)]
  simp [witt_transform_of_linear_independent]

private theorem special_linear_word_one (R : RankOneRootRelations u v) : special_linear_word u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = elementary_sl_matrix 0 := by apply special_linear_ext_1 <;> simp
  rw [h, special_linear_word_elementary, R.root_relation_zero_eq_one]

private theorem map_weyl_one (R : RankOneRootRelations u v) : special_linear_word u v (exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1) = exists_uniform_distance_coefficient u v 1 := by
  obtain ⟨h_arg_9847, -, h_loc_22824, h_arg_8618⟩ := special_linear_element_bound (one_ne_zero (α := F))
  rw [linear_word_factorization (by rw [h_loc_22824]; exact one_ne_zero), h_arg_9847, h_loc_22824, h_arg_8618]
  simp [R.root_relation_zero_eq_one]

private theorem special_linear_word_elementary_mul (R : RankOneRootRelations u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    special_linear_word u v (elementary_sl_matrix β * g) = v β * special_linear_word u v g := by
  have symplectic_entry_eq_dot_product : (elementary_sl_matrix β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [special_linear_mul_entry]
  have h_loc_17818 : (elementary_sl_matrix β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [special_linear_mul_entry]
  have frame_sub_ne_zero : (elementary_sl_matrix β * g) 1 0 = g 1 0 := by simp [special_linear_mul_entry]
  have h_loc_8636 : (elementary_sl_matrix β * g) 1 1 = g 1 1 := by simp [special_linear_mul_entry]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using special_linear_det_eq_one g
    rw [witt_transform_factorization hc, witt_transform_factorization (frame_sub_ne_zero.trans hc), h_loc_17818, h_loc_8636, ← mul_assoc, R.negative_root_mul_torus hd, mul_assoc,
      ← R.map_add_1]
    congr 2
    ring
  · rw [linear_word_factorization hc, linear_word_factorization (frame_sub_ne_zero ▸ hc), symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636, ← mul_assoc, ← mul_assoc, ← R.map_add_1]
    congr 3
    field_simp
    ring

private theorem special_linear_word_generator_mul (R : RankOneRootRelations u v) (g : SpecialLinearGroup (Fin 2) F) :
    special_linear_word u v (exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1 * g) = exists_uniform_distance_coefficient u v 1 * special_linear_word u v g := by
  obtain ⟨h_arg_9847, h_loc_2786, h_loc_22824, h_arg_8618⟩ := special_linear_element_bound (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1
  have symplectic_entry_eq_dot_product : (W * g) 0 0 = -g 1 0 := by simp [special_linear_mul_entry, h_arg_9847, h_loc_2786]
  have h_loc_17818 : (W * g) 0 1 = -g 1 1 := by simp [special_linear_mul_entry, h_arg_9847, h_loc_2786]
  have frame_sub_ne_zero : (W * g) 1 0 = g 0 0 := by simp [special_linear_mul_entry, h_loc_22824, h_arg_8618]
  have h_loc_8636 : (W * g) 1 1 = g 0 1 := by simp [special_linear_mul_entry, h_loc_22824, h_arg_8618]
  have dif_105 := special_linear_det_eq_one g
  by_cases hc : g 1 0 = 0
  ·
    have eventually_det_norm_controls_sum : g 0 0 * g 1 1 = 1 := by linear_combination dif_105 + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one eventually_det_norm_controls_sum
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left eventually_det_norm_controls_sum
    rw [witt_transform_factorization hc, linear_word_factorization (frame_sub_ne_zero ▸ left_ne_zero_of_mul_eq_one eventually_det_norm_controls_sum), symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636, hc, neg_zero,
      zero_div, R.root_relation_zero_eq_one, one_mul, ← mul_assoc, R.weyl_form_eq_coefficient_inv hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -dif_105 + g 1 1 * ha
    rw [linear_word_factorization hc, witt_transform_factorization (frame_sub_ne_zero.trans ha), h_loc_17818, h_loc_8636, ha, zero_div, R.root_relation_zero_eq_one, one_mul, ← mul_assoc,
      R.weyl_one_mul_weyl hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination dif_105
    rw [linear_word_factorization hc, linear_word_factorization (frame_sub_ne_zero ▸ ha), symplectic_entry_eq_dot_product, frame_sub_ne_zero, h_loc_8636]
    symm
    calc exists_uniform_distance_coefficient u v 1 * (v (g 0 0 / g 1 0) * exists_uniform_distance_coefficient u v (g 1 0) * v (g 1 1 / g 1 0))
        = exists_uniform_distance_coefficient u v 1 * v (g 0 0 / g 1 0) * exists_uniform_distance_coefficient u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (exists_uniform_distance_coefficient u v 1 * exists_uniform_distance_coefficient u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.weyl_intertwines_unipotents]; group
      _ = v (-g 1 0 / g 0 0) * exists_uniform_distance_coefficient u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * witt_transform_of_linear_independent u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.mul_vec_eq_derivative_sum hs, R.weyl_one_mul_weyl hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (exists_uniform_distance_coefficient u v (-(g 0 0 / g 1 0)) * witt_transform_of_linear_independent u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.negative_root_mul_torus ht]; group
      _ = v (-g 1 0 / g 0 0) * exists_uniform_distance_coefficient u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.witt_transform_mul hs ht, hmid, ← R.map_add_1, hright]

private def root_relation_subgroup (R : RankOneRootRelations u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, special_linear_word u v (x * g) = special_linear_word u v x * special_linear_word u v g}
  one_mem' g := by rw [one_mul, R.special_linear_word_one, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.special_linear_word_one] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]

private theorem special_linear_word_mul (R : RankOneRootRelations u v) (x g : SpecialLinearGroup (Fin 2) F) :
    special_linear_word u v (x * g) = special_linear_word u v x * special_linear_word u v g := by
  have h_loc_7700 : ∀ β : F, elementary_sl_matrix β ∈ R.root_relation_subgroup := fun β g => by
    rw [R.special_linear_word_elementary_mul, special_linear_word_elementary]
  have h_loc_17576 : exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix (1 : F) ∈ R.root_relation_subgroup := fun g => by
    rw [R.special_linear_word_generator_mul, R.map_weyl_one]
  have h_loc_20391 : ∀ a : F, special_linear_element a ∈ R.root_relation_subgroup := fun a => by
    rw [← R.root_relation_subgroup.mul_mem_cancel_right h_loc_17576, ← weyl_element_matrix]
    exact R.root_relation_subgroup.mul_mem h_loc_17576 (h_loc_7700 _)
  have htop : ⊤ ≤ R.root_relation_subgroup := by
    rw [← special_linear_generators_closure, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [h_loc_20391 a, h_loc_7700 b]
  exact htop (Subgroup.mem_top x) g

private theorem special_linear_word_root (R : RankOneRootRelations u v) (a : F) : special_linear_word u v (special_linear_element a) = u a := by
  have h := congrArg (special_linear_word u v) (weyl_element_matrix a)
  rw [R.special_linear_word_mul, R.special_linear_word_mul, R.map_weyl_one, special_linear_word_elementary, R.weyl_intertwines_unipotents, neg_neg] at h
  exact (mul_right_cancel h).symm
end RankOneRootRelations

theorem rank_one_conjugation_relations {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (wed_100 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, exists_uniform_distance_coefficient u v t * u a = v (-a / t ^ 2) * exists_uniform_distance_coefficient u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, exists_uniform_distance_coefficient u v t * v b = u (-(t ^ 2 * b)) * exists_uniform_distance_coefficient u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v t * (exists_uniform_distance_coefficient u v 1)⁻¹) =
      exists_uniform_distance_coefficient u v (s * t) * (exists_uniform_distance_coefficient u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (special_linear_element a) = u a) ∧ ∀ b, ρ (elementary_sl_matrix b) = v b :=
  have R : RankOneRootRelations u v := ⟨hu, wed_100, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (special_linear_word u v) R.special_linear_word_mul, R.special_linear_word_root, RankOneRootRelations.special_linear_word_elementary⟩
end Ari_102.PrimeLocalAnalysis
