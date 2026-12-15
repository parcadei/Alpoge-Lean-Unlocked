module

public import P.FiniteGroupNormCondition_M55825

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

namespace FiniteEnumeration_9

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subgroup_map_subtype_equiv (H : Subgroup G) (K : Subgroup H) : K ≃* K.map H.subtype :=
  K.equivMapOfInjective H.subtype H.subtype_injective

theorem coe_subgroup_map_equiv (H : Subgroup G) (K : Subgroup H) (w : K) :
    ((subgroup_map_subtype_equiv H K w : K.map H.subtype) : G) = ((w : H) : G) := by
  first
    | rfl
    | simp [mapEquiv, Subgroup.coe_equivMapOfInjective_apply]

theorem induced_function_sum_smul (H : Subgroup G) {ι : Type*} [Fintype ι] (c : ι → ℂ) (u : ι → H → ℂ)
    (g : G) : induced_function_condition H (fun h => ∑ i, c i * u i h) g = ∑ i, c i * induced_function_condition H (u i) g := by
  unfold induced_function_condition
  have hx : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then ∑ i, c i * u i ⟨x⁻¹ * g * x, h⟩ else 0) =
      ∑ i, c i * (if h : x⁻¹ * g * x ∈ H then u i ⟨x⁻¹ * g * x, h⟩ else 0) := by
    intro x
    split_ifs <;> simp
  simp_rw [hx, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem induced_function_trans (H : Subgroup G) (K : Subgroup H) (φ : K → ℂ) (g : G) :
    induced_function_condition H (induced_function_condition K φ) g =
      induced_function_condition (K.map H.subtype) (fun z => φ ((subgroup_map_subtype_equiv H K).symm z)) g := by
  let F : G → ℂ := fun z =>
    if h : z ∈ K.map H.subtype then φ ((subgroup_map_subtype_equiv H K).symm ⟨z, h⟩) else 0
  have h_le_5751 : ∀ {z : G}, z ∈ K.map H.subtype → z ∈ H := by
    intro z hz
    obtain ⟨w, -, rfl⟩ := Subgroup.mem_map.mp hz
    exact w.2
  have hinner : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then induced_function_condition K φ ⟨x⁻¹ * g * x, h⟩ else 0) =
      (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    intro x
    by_cases h : x⁻¹ * g * x ∈ H
    · rw [dif_pos h]
      unfold induced_function_condition
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have co_mul_vec_eq_map_of_real_mul_vec : ((y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y : H) : G) = (x * y)⁻¹ * g * (x * y) := by
        show (y : G)⁻¹ * (x⁻¹ * g * x) * y = (x * y)⁻¹ * g * (x * y)
        group
      by_cases hk : y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y ∈ K
      · have hm : (x * y)⁻¹ * g * (x * y) ∈ K.map H.subtype := by
          rw [← co_mul_vec_eq_map_of_real_mul_vec]
          exact Subgroup.mem_map_of_mem _ hk
        rw [dif_pos hk]
        simp only [F, dif_pos hm]
        congr 1
        rw [eq_comm, MulEquiv.symm_apply_eq]
        apply Subtype.ext
        rw [coe_subgroup_map_equiv]
        exact co_mul_vec_eq_map_of_real_mul_vec.symm
      · have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          rw [← co_mul_vec_eq_map_of_real_mul_vec]
          intro hm'
          exact hk ((Subgroup.mem_map_iff_mem H.subtype_injective).mp hm')
        rw [dif_neg hk]
        simp only [F, dif_neg hm]
    · rw [dif_neg h]
      have hz : ∀ y : H, F ((x * y)⁻¹ * g * (x * y)) = 0 := by
        intro y
        have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          intro hm'
          apply h
          have hconj : x⁻¹ * g * x = (y : G) * ((x * y)⁻¹ * g * (x * y)) * (y : G)⁻¹ := by
            group
          rw [hconj]
          exact H.mul_mem (H.mul_mem y.2 (h_le_5751 hm')) (H.inv_mem y.2)
        simp only [F, dif_neg hm]
      rw [Finset.sum_congr rfl fun y _ => hz y]
      simp
  have hL : induced_function_condition H (induced_function_condition K φ) g =
      (Nat.card H : ℂ)⁻¹ * ∑ x : G, (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    show (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, (if h : x⁻¹ * g * x ∈ H then induced_function_condition K φ ⟨x⁻¹ * g * x, h⟩ else 0) = _
    congr 1
    exact Finset.sum_congr rfl fun x _ => hinner x
  have hswap : ∑ x : G, ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) =
      (Nat.card H : ℂ) * ∑ z : G, F (z⁻¹ * g * z) := by
    rw [Finset.sum_comm]
    have hy : ∀ y : H, ∑ x : G, F ((x * y)⁻¹ * g * (x * y)) = ∑ z : G, F (z⁻¹ * g * z) :=
      fun y => Equiv.sum_comp (Equiv.mulRight (y : G)) (fun z => F (z⁻¹ * g * z))
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hcard : Nat.card (K.map H.subtype) = Nat.card K :=
    (Nat.card_congr (subgroup_map_subtype_equiv H K).toEquiv).symm
  have hR : induced_function_condition (K.map H.subtype) (fun z => φ ((subgroup_map_subtype_equiv H K).symm z)) g =
      (Nat.card K : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) := by
    show (Nat.card (K.map H.subtype) : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) = _
    rw [hcard]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hL, hR, ← Finset.mul_sum, hswap, mul_left_comm, inv_mul_cancel_left₀ hH]

theorem induced_subgroup_character_trans (H : Subgroup G) (K : Subgroup H) (ψ : K →* ℂˣ) (g : G) :
    induced_function_condition H (subgroup_character_value_1 K ψ) g =
      subgroup_character_value_1 (K.map H.subtype) (ψ.comp (subgroup_map_subtype_equiv H K).symm.toMonoidHom) g :=
  induced_function_trans H K (fun k => (ψ k : ℂ)) g

end FiniteEnumeration_9

theorem finite_group_norm_condition.induced_function_condition {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {f : H → ℂ}
    (hf : finite_group_norm_condition f) : finite_group_norm_condition (induced_function_condition H f) := by
  obtain ⟨ι, hι, K, ψ, n, hfK⟩ := hf
  refine ⟨ι, hι, fun i => (K i).map H.subtype,
    fun i => (ψ i).comp (FiniteEnumeration_9.subgroup_map_subtype_equiv H (K i)).symm.toMonoidHom, n, fun g => ?_⟩
  have h_loc_24996 : f = fun h => ∑ i, (n i : ℂ) * subgroup_character_value_1 (K i) (ψ i) h := funext hfK
  calc ExtendedRiemannHypothesis_1.induced_function_condition H f g
      = ExtendedRiemannHypothesis_1.induced_function_condition H (fun h => ∑ i, (n i : ℂ) * subgroup_character_value_1 (K i) (ψ i) h) g := by rw [h_loc_24996]
    _ = ∑ i, (n i : ℂ) * ExtendedRiemannHypothesis_1.induced_function_condition H (subgroup_character_value_1 (K i) (ψ i)) g :=
        FiniteEnumeration_9.induced_function_sum_smul H _ _ g
    _ = ∑ i, (n i : ℂ) * subgroup_character_value_1 ((K i).map H.subtype)
          ((ψ i).comp (FiniteEnumeration_9.subgroup_map_subtype_equiv H (K i)).symm.toMonoidHom) g :=
        Finset.sum_congr rfl fun i _ => by rw [FiniteEnumeration_9.induced_subgroup_character_trans]

end ExtendedRiemannHypothesis_1
