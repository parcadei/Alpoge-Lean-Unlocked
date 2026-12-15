import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace finite_field_index_property

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem has_value_at_unique (exi_115 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (wed_100 : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (exi_115 r v).1 wed_100
  obtain ⟨_, rfl⟩ := (exi_115 r u).1 hu
  rfl

theorem residue_congr_mul (exi_115 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (finite_family_of_valuation_bound : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (exi_115 r v).1 hrv
  obtain ⟨hs, rfl⟩ := (exi_115 s u).1 finite_family_of_valuation_bound
  refine (exi_115 _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem place_val_linear_combination (exi_115 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((exi_115 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((exi_115 _ _).1 (h i)).2
  refine (exi_115 _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem has_value_at_prod (exi_115 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((exi_115 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((exi_115 _ _).1 (h i)).2
  refine (exi_115 _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem div_omit_eq_mul_div_prod {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / omit_coordinate i w = a * w i / ∏ j, w j := by
  have hO : omit_coordinate i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [omit_coordinate]
  ring

end finite_field_index_property

theorem finite_field_index_property : natural_field_condition_3 := by
  unfold natural_field_condition_3 valuation_divisor_condition
  intro local_measure_eq h_subset_62 K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' wed_100 hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, exi_115⟩ := h_subset_62 ℂ K X P b hP hb
  have e1 : exists_common_source_indices D c y = row_100 D z' * exists_common_source_indices D' c y := ((local_measure_eq ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨finite_field_index_property.has_value_at_unique exi_115 hs (by rw [e1]; exact finite_field_index_property.residue_congr_mul exi_115 hδ hs'),
    fun hw l => ?_⟩
  have e2 : derivation_array_expression D c y (z' l) = ∑ i, D i (z' l) * derivation_array_expression D c y (z i) :=
    ((local_measure_eq ℂ K p t D c y (z' l)).2 D z hD).1
  have spe_100 : derivation_array_expression D c y (z' l) = row_100 D z' * derivation_array_expression D' c y (z' l) :=
    ((local_measure_eq ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (derivation_array_expression D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      derivation_array_expression D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h_loc_21736 : (derivation_array_expression D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      derivation_array_expression D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (derivation_array_expression D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = row_100 D z' * (∏ j, z j) *
        ((derivation_array_expression D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, h_loc_21736]
    rw [show (∑ i, derivation_array_expression D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * derivation_array_expression D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, spe_100]
    ring
  have hL := finite_field_index_property.residue_congr_mul exi_115 (finite_field_index_property.has_value_at_prod exi_115 Finset.univ z' w' fun j =>
      (wed_100 j).2.1) (finite_field_index_property.place_val_linear_combination exi_115 Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      finite_field_index_property.residue_congr_mul exi_115 (finite_field_index_property.residue_congr_mul exi_115 (wed_100 i).2.2.1 (wed_100 i).1)
        ((wed_100 l).2.2.2.2 i))
  have hR := finite_field_index_property.residue_congr_mul exi_115 (finite_field_index_property.residue_congr_mul exi_115 hδ
      (finite_field_index_property.has_value_at_prod exi_115 Finset.univ z w fun j => (wed_100 j).1))
      (finite_field_index_property.residue_congr_mul exi_115 (wed_100 l).2.2.2.1 (wed_100 l).2.1)
  rw [key] at hL
  have E := finite_field_index_property.has_value_at_unique exi_115 hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / omit_coordinate i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [finite_field_index_property.div_omit_eq_mul_div_prod w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / omit_coordinate l w') := by
        rw [finite_field_index_property.div_omit_eq_mul_div_prod w' (fun j => (hw j).2)]

end w_arith.uniform_bombieri_lang
