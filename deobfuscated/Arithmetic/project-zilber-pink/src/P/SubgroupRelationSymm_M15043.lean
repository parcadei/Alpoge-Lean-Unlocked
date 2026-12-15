import Mathlib
import P.SquareCornerBounds_M61624

set_option autoImplicit false

namespace finite_scale_index.finitary_prime_condition

section h_arg_8422
variable {Z : Type} [Group Z]

noncomputable def relative_subgroup_index (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def subgroup_compatibility (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem subgroup_relation_symm {A B : Subgroup Z} (h : subgroup_compatibility A B) : subgroup_compatibility B A := ⟨h.2, h.1⟩

theorem commensurable_trans {A B C : Subgroup Z} (h : subgroup_compatibility A B) (h' : subgroup_compatibility B C) : subgroup_compatibility A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem relative_index_eq_ratio (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    relative_subgroup_index A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold relative_subgroup_index
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem relative_index_mul {A B C : Subgroup Z} (h : subgroup_compatibility A B) (h' : subgroup_compatibility B C) :
    relative_subgroup_index A B * relative_subgroup_index B C = relative_subgroup_index A C := by
  have hAC := commensurable_trans h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have h_le_1636 : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have bounded_relation_complexity_of_projection : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have legendre_parameter : D ≤ A := inf_le_left.trans inf_le_left
  have h_le_5680 : D ≤ B := inf_le_left.trans inf_le_right
  have h_le_120 : D ≤ C := inf_le_right
  rw [ relative_index_eq_ratio D A B legendre_parameter h_le_5680 dA, relative_index_eq_ratio D B C h_le_5680 h_le_120 h_le_1636, relative_index_eq_ratio D A C legendre_parameter h_le_120 dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h_le_1636
  field_simp

theorem group_factor_mul_swap {A B : Subgroup Z} (h : subgroup_compatibility A B) : relative_subgroup_index A B * relative_subgroup_index B A = 1 := by
  unfold relative_subgroup_index
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem subgroup_index_pos {A B : Subgroup Z} (h : subgroup_compatibility A B) : 0 < relative_subgroup_index A B := by
  unfold relative_subgroup_index
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem relative_index_map (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    relative_subgroup_index (A.map f) (B.map f) = relative_subgroup_index A B := by
  unfold relative_subgroup_index
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem subgroup_relation_map (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : subgroup_compatibility A B) :
    subgroup_compatibility (A.map f) (B.map f) := by
  unfold subgroup_compatibility
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev group_endomorphism (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem group_endomorphism_injective (z : Z) : Function.Injective (group_endomorphism z) := (MulAut.conj z).injective

theorem group_endomorphism_comp (a b : Z) : (group_endomorphism b).comp (group_endomorphism a) = group_endomorphism (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem map_map_group_endomorphism (K : Subgroup Z) (a b : Z) : (K.map (group_endomorphism a)).map (group_endomorphism b) = K.map (group_endomorphism (b * a)) := by
  rw [Subgroup.map_map, group_endomorphism_comp]

theorem subgroup_map_one (K : Subgroup Z) : K.map (group_endomorphism 1) = K := by
  have : group_endomorphism (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end h_arg_8422

theorem group_action_property : conjugate_rel_index_product_formula := by
  intro Z _ K S t w hw hK h_loc_20812 hSK
  intro K₂
  have h_loc_23172 : ∀ z : Z, subgroup_compatibility K (K.map (group_endomorphism z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (group_endomorphism z⁻¹)) (group_endomorphism_injective z)
    rw [ map_map_group_endomorphism, mul_inv_cancel, subgroup_map_one] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, subgroup_compatibility (K.map (group_endomorphism a)) (K.map (group_endomorphism b)) := fun a b =>
    commensurable_trans (subgroup_relation_symm (h_loc_23172 a)) (h_loc_23172 b)
  have exists_field_of_contains_special_linear : subgroup_compatibility K S := ⟨hSK, h_loc_20812⟩
  set δ := relative_subgroup_index (K.map (group_endomorphism t)) K with hδ
  have s1 : relative_subgroup_index (K.map (group_endomorphism t⁻¹)) K = relative_subgroup_index K (K.map (group_endomorphism t)) := by
    rw [← relative_index_map (group_endomorphism t) (group_endomorphism_injective t), map_map_group_endomorphism, mul_inv_cancel, subgroup_map_one]
  have s1' : δ * relative_subgroup_index (K.map (group_endomorphism t⁻¹)) K = 1 := by
    rw [s1]; exact group_factor_mul_swap (subgroup_relation_symm (h_loc_23172 t))
  have s2 : relative_subgroup_index (K.map (group_endomorphism (w * t * w⁻¹))) K = δ := by
    rw [← relative_index_map (group_endomorphism w⁻¹) (group_endomorphism_injective w⁻¹), map_map_group_endomorphism,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := relative_index_mul (cm2 (t * w⁻¹) t) (subgroup_relation_symm (h_loc_23172 t))
    have dot_product_singleton_words := relative_index_mul (subgroup_relation_symm (h_loc_23172 (t * w⁻¹))) (h_loc_23172 w⁻¹)
    rw [← dot_product_singleton_words, ← m1]
    have e : relative_subgroup_index (K.map (group_endomorphism (t * w⁻¹))) (K.map (group_endomorphism t)) = relative_subgroup_index (K.map (group_endomorphism w⁻¹)) K := by
      rw [← relative_index_map (group_endomorphism t) (group_endomorphism_injective t) (K.map (group_endomorphism w⁻¹)) K, map_map_group_endomorphism]
    rw [e, mul_comm (relative_subgroup_index _ K) δ, mul_assoc, group_factor_mul_swap (subgroup_relation_symm (h_loc_23172 w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have finrank_rat_cast_pos : 0 < δ := subgroup_index_pos (subgroup_relation_symm (h_loc_23172 t))
  have d1 : δ = 1 := by nlinarith
  have h_loc_9132 : subgroup_compatibility K₂ S := commensurable_trans (subgroup_relation_symm (h_loc_23172 t)) exists_field_of_contains_special_linear
  refine ⟨h_loc_9132.1, ?_⟩
  have key : relative_subgroup_index K₂ S = relative_subgroup_index K S := by
    rw [← relative_index_mul (subgroup_relation_symm (h_loc_23172 t)) exists_field_of_contains_special_linear]
    show δ * _ = _
    rw [d1, one_mul]
  unfold relative_subgroup_index at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_loc_9132.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_loc_20812
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end finite_scale_index.finitary_prime_condition
