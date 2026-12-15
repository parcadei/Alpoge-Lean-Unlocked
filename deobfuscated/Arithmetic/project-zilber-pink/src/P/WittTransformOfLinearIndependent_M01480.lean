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
def diagonal_unit (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem special_linear_det_eq_one (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem special_linear_ext_1 {g k : SpecialLinearGroup (Fin 2) A} (h_loc_19828 : g 0 0 = k 0 0)
    (hei_103 : g 0 1 = k 0 1) (hlo_156 : g 1 0 = k 1 0) (h_loc_5274 : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem special_linear_mul_entry (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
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
private theorem elementary_matrix_factorization (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = elementary_sl_matrix ((g 0 0 - 1) * c') * special_linear_element (g 1 0) * elementary_sl_matrix ((g 1 1 - 1) * c') := by
  have hd := special_linear_det_eq_one g
  apply special_linear_ext_1 <;> simp [special_linear_mul_entry]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem special_linear_generators_closure [IsLocalRing A] :
    Subgroup.closure (Set.range (special_linear_element (A := A)) ∪ Set.range elementary_sl_matrix) = ⊤ := by
  set S := Set.range (special_linear_element (A := A)) ∪ Set.range elementary_sl_matrix
  have hL (a : A) : special_linear_element a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : elementary_sl_matrix b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [elementary_matrix_factorization k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = special_linear_element (-1) * (special_linear_element 1 * g) by apply special_linear_ext_1 <;> simp [special_linear_mul_entry]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [special_linear_mul_entry, special_linear_lower_left, special_linear_lower_right, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← special_linear_det_eq_one g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem upper_triangular_sl_factorization (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diagonal_unit t * elementary_sl_matrix β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using special_linear_det_eq_one g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, special_linear_ext_1 ?_ ?_ ?_ ?_⟩ <;>
    simp [special_linear_mul_entry, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def exists_uniform_distance_coefficient {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem special_linear_element_bound {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 0 0 = 0 ∧ exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 0 1 = -t⁻¹ ∧
      exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 1 0 = t ∧ exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t 1 1 = 0 := by
  simp [exists_uniform_distance_coefficient, special_linear_mul_entry, ht]
theorem inverse_quotient_torus_formula (t : Fˣ) :
    exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix t * (exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1)⁻¹ = diagonal_unit t := by
  obtain ⟨a0, a1, a2, a3⟩ := special_linear_element_bound t.ne_zero
  obtain ⟨exi_122, evr_100, blm_100, def_100⟩ := special_linear_element_bound (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply special_linear_ext_1 <;> simp [special_linear_mul_entry, *]
private theorem weyl_element_matrix (a : F) :
    exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1 * elementary_sl_matrix (-a) = special_linear_element a * exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1 := by
  obtain ⟨exi_122, evr_100, blm_100, def_100⟩ := special_linear_element_bound (F := F) one_ne_zero
  apply special_linear_ext_1 <;> simp [special_linear_mul_entry, *]

end

private structure RankOneRootRelations {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  map_add_eq_mul_2 : ∀ a b, u (a + b) = u a * u b
  map_add_1 : ∀ a b, v (a + b) = v a * v b
  weyl_mul_root : ∀ t ≠ 0, ∀ a, exists_uniform_distance_coefficient u v t * u a = v (-a / t ^ 2) * exists_uniform_distance_coefficient u v t
  weyl_mul_lower : ∀ t ≠ 0, ∀ b, exists_uniform_distance_coefficient u v t * v b = u (-(t ^ 2 * b)) * exists_uniform_distance_coefficient u v t
  normalized_mul : ∀ s ≠ 0, ∀ t ≠ 0, exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v t * (exists_uniform_distance_coefficient u v 1)⁻¹) =
    exists_uniform_distance_coefficient u v (s * t) * (exists_uniform_distance_coefficient u v 1)⁻¹
private def witt_transform_of_linear_independent {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  exists_uniform_distance_coefficient u v t * (exists_uniform_distance_coefficient u v 1)⁻¹
private def special_linear_word {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then witt_transform_of_linear_independent u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * exists_uniform_distance_coefficient u v (g 1 0) * v (g 1 1 / g 1 0)

namespace RankOneRootRelations
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem mul_bad_place_weight_le_height (R : RankOneRootRelations u v) : u 0 = 1 := by simpa using R.map_add_eq_mul_2 0 0
private theorem root_relation_zero_eq_one (R : RankOneRootRelations u v) : v 0 = 1 := by simpa using R.map_add_1 0 0
private theorem root_neg_eq_inv (R : RankOneRootRelations u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.map_add_eq_mul_2, neg_add_cancel, R.mul_bad_place_weight_le_height])
private theorem negative_root_neg_eq_inv (R : RankOneRootRelations u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.map_add_1, neg_add_cancel, R.root_relation_zero_eq_one])
private theorem weyl_neg_eq_inv (R : RankOneRootRelations u v) (t : F) : exists_uniform_distance_coefficient u v (-t) = (exists_uniform_distance_coefficient u v t)⁻¹ := by
  simp only [exists_uniform_distance_coefficient, inv_neg, neg_neg, R.root_neg_eq_inv, R.negative_root_neg_eq_inv]
  group
private theorem weyl_eq_opposite_product (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_mul_root t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, exists_uniform_distance_coefficient]
  group
private theorem mul_vec_eq_derivative_sum (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * exists_uniform_distance_coefficient u v t * v t⁻¹ := by
  rw [R.weyl_eq_opposite_product ht, R.negative_root_neg_eq_inv]
  group
private theorem weyl_one_mul_positive_root (R : RankOneRootRelations u v) (a : F) :
    exists_uniform_distance_coefficient u v 1 * u a = v (-a) * exists_uniform_distance_coefficient u v 1 := by
  simpa using R.weyl_mul_root 1 one_ne_zero a
private theorem weyl_intertwines_unipotents (R : RankOneRootRelations u v) (b : F) :
    exists_uniform_distance_coefficient u v 1 * v b = u (-b) * exists_uniform_distance_coefficient u v 1 := by
  simpa using R.weyl_mul_lower 1 one_ne_zero b
private theorem negative_root_mul_torus (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * witt_transform_of_linear_independent u v t = witt_transform_of_linear_independent u v t * v (β * t ^ 2) := by
  have h1 := R.weyl_one_mul_positive_root (-(β * t ^ 2))
  have h2 := R.weyl_mul_root t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [witt_transform_of_linear_independent, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem weyl_form_eq_coefficient_inv (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v 1 * witt_transform_of_linear_independent u v t = exists_uniform_distance_coefficient u v t⁻¹ := by
  have eventually_one_le_weighted_norm_sq (a : F) : exists_uniform_distance_coefficient u v 1 * u a * (exists_uniform_distance_coefficient u v 1)⁻¹ = v (-a) := by
    rw [R.weyl_one_mul_positive_root, mul_inv_cancel_right]
  have commuting_span_involution_bound (b : F) : exists_uniform_distance_coefficient u v 1 * v (-b) * (exists_uniform_distance_coefficient u v 1)⁻¹ = u b := by
    rw [R.weyl_intertwines_unipotents, neg_neg, mul_inv_cancel_right]
  have hn : exists_uniform_distance_coefficient u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.weyl_eq_opposite_product (inv_ne_zero ht), inv_inv, ← commuting_span_involution_bound t⁻¹, ← eventually_one_le_weighted_norm_sq t, witt_transform_of_linear_independent, hn]
  group
private theorem witt_transform_mul (R : RankOneRootRelations u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v s * witt_transform_of_linear_independent u v t = exists_uniform_distance_coefficient u v (s * t⁻¹) := by
  have e := R.normalized_mul s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc exists_uniform_distance_coefficient u v s * witt_transform_of_linear_independent u v t
      = exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v 1 * witt_transform_of_linear_independent u v t) := by group
    _ = _ := by rw [R.weyl_form_eq_coefficient_inv ht]; exact mul_right_cancel e
private theorem weyl_one_mul_weyl (R : RankOneRootRelations u v) {t : F} (ht : t ≠ 0) :
    exists_uniform_distance_coefficient u v 1 * exists_uniform_distance_coefficient u v t = witt_transform_of_linear_independent u v (-t⁻¹) := by
  have h4 := R.normalized_mul (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.weyl_neg_eq_inv, mul_inv_cancel] at h4
  have e := R.witt_transform_mul (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [witt_transform_of_linear_independent, R.weyl_neg_eq_inv, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.weyl_form_eq_coefficient_inv ht
  simp only [witt_transform_of_linear_independent] at o
  rw [witt_transform_of_linear_independent, R.weyl_neg_eq_inv, ← e, ← o, ← mul_one (exists_uniform_distance_coefficient u v 1 * exists_uniform_distance_coefficient u v t), ← h4]
  group

private theorem witt_transform_factorization {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    special_linear_word u v g = witt_transform_of_linear_independent u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [special_linear_word, h]
private theorem linear_word_factorization {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    special_linear_word u v g = v (g 0 0 / g 1 0) * exists_uniform_distance_coefficient u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [special_linear_word, h]
private theorem special_linear_word_elementary (b : F) : special_linear_word u v (elementary_sl_matrix b) = v b := by
  rw [witt_transform_factorization rfl]; simp [witt_transform_of_linear_independent]
private theorem special_linear_word_one (R : RankOneRootRelations u v) : special_linear_word u v 1 = 1 := by
  rw [witt_transform_factorization (by simp)]; simp [witt_transform_of_linear_independent, R.root_relation_zero_eq_one]
private theorem map_weyl_one (R : RankOneRootRelations u v) :
    special_linear_word u v (exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1) = exists_uniform_distance_coefficient u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := special_linear_element_bound (F := F) one_ne_zero
  rw [linear_word_factorization (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.root_relation_zero_eq_one]
private theorem special_linear_word_elementary_mul (R : RankOneRootRelations u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    special_linear_word u v (elementary_sl_matrix β * g) = v β * special_linear_word u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := special_linear_det_eq_one g
    rw [h, mul_zero, sub_zero] at hd
    rw [witt_transform_factorization (by simp [special_linear_mul_entry, h]), witt_transform_factorization h, ← mul_assoc,
      R.negative_root_mul_torus (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.map_add_1]
    congr 2 <;> simp [special_linear_mul_entry]; ring
  · rw [linear_word_factorization (by simpa [special_linear_mul_entry] using h), linear_word_factorization h, ← mul_assoc, ← mul_assoc,
      ← R.map_add_1]
    congr 3
    all_goals simp [special_linear_mul_entry]
    field_simp
    ring
private theorem special_linear_word_generator_mul (R : RankOneRootRelations u v) (g : SpecialLinearGroup (Fin 2) F) :
    special_linear_word u v (exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1 * g) = exists_uniform_distance_coefficient u v 1 * special_linear_word u v g := by
  obtain ⟨wei_121, tez_100, twm_100, analytic_tensor_entry⟩ := special_linear_element_bound (F := F) one_ne_zero
  have e0 (j) : (exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1 * g) 0 j = -g 1 j := by simp [special_linear_mul_entry, wei_121, tez_100]
  have e1 (j) : (exists_uniform_distance_coefficient (special_linear_element (A := F)) elementary_sl_matrix 1 * g) 1 j = g 0 j := by simp [special_linear_mul_entry, twm_100, analytic_tensor_entry]
  have dif_105 := special_linear_det_eq_one g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at dif_105
    have hd := right_ne_zero_of_mul_eq_one dif_105
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left dif_105
    rw [linear_word_factorization (by rw [e1, ha]; exact inv_ne_zero hd), witt_transform_factorization hc, ← mul_assoc,
      R.weyl_form_eq_coefficient_inv hd, e0, e1, e1, ha, hc]
    simp [R.root_relation_zero_eq_one]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at dif_105
      field_simp
      linear_combination -dif_105
    rw [witt_transform_factorization (by rw [e1, ha]), linear_word_factorization hc, ha, zero_div, R.root_relation_zero_eq_one, one_mul,
      ← mul_assoc, R.weyl_one_mul_weyl hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [linear_word_factorization (by rwa [e1]), linear_word_factorization hc, ← mul_assoc, ← mul_assoc, R.weyl_intertwines_unipotents,
    R.mul_vec_eq_derivative_sum hx, mul_assoc _ (exists_uniform_distance_coefficient u v 1), R.weyl_one_mul_weyl hc, mul_assoc (_ * _) (v _),
    R.negative_root_mul_torus hc', ← mul_assoc, mul_assoc (v _) (exists_uniform_distance_coefficient u v (-(g 0 0 / g 1 0))),
    R.witt_transform_mul hx hc', mul_assoc _ (v _), ← R.map_add_1, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -dif_105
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
  have hU (b : F) : elementary_sl_matrix b ∈ R.root_relation_subgroup := fun g => by
    rw [R.special_linear_word_elementary_mul, special_linear_word_elementary]
  have hW : exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1 ∈ R.root_relation_subgroup := fun g => by
    rw [R.special_linear_word_generator_mul, R.map_weyl_one]
  have : ⊤ ≤ R.root_relation_subgroup := by
    rw [← special_linear_generators_closure (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (weyl_element_matrix a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem special_linear_word_root (R : RankOneRootRelations u v) (a : F) : special_linear_word u v (special_linear_element a) = u a := by
  have h := R.special_linear_word_mul (special_linear_element a) (exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1)
  rw [← weyl_element_matrix, R.special_linear_word_mul, R.map_weyl_one, special_linear_word_elementary, R.weyl_intertwines_unipotents,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end RankOneRootRelations
theorem rank_one_conjugation_relations {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (wed_100 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, exists_uniform_distance_coefficient u v t * u a = v (-a / t ^ 2) * exists_uniform_distance_coefficient u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, exists_uniform_distance_coefficient u v t * v b = u (-(t ^ 2 * b)) * exists_uniform_distance_coefficient u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, exists_uniform_distance_coefficient u v s * (exists_uniform_distance_coefficient u v 1)⁻¹ * (exists_uniform_distance_coefficient u v t * (exists_uniform_distance_coefficient u v 1)⁻¹) =
      exists_uniform_distance_coefficient u v (s * t) * (exists_uniform_distance_coefficient u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (special_linear_element a) = u a) ∧ ∀ b, ρ (elementary_sl_matrix b) = v b := by
  have R : RankOneRootRelations u v := ⟨hu, wed_100, h₁, h₂, h₃⟩
  exact ⟨⟨⟨special_linear_word u v, R.special_linear_word_one⟩, R.special_linear_word_mul⟩, R.special_linear_word_root,
    fun b => RankOneRootRelations.special_linear_word_elementary b⟩

end Ari_102.PrimeLocalAnalysis
