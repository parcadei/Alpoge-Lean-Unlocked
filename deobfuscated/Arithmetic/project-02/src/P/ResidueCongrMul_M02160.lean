import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace prime_set_field_property

open w_arith.V.SchemeSetting_1

variable {K : Type} [Field K] [Algebra ℂ K] {X : ProjectiveImageCriterion ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)} {ev : exists_column_choice_for_det_product q →ₐ[ℂ] ℂ}

theorem has_value_at_unique (exi_115 : ∀ r v, has_value_at X r P v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : has_value_at X r P u) (wed_100 : has_value_at X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (exi_115 _ _).1 hu
  obtain ⟨h2, rfl⟩ := (exi_115 _ _).1 wed_100
  rfl

theorem residue_congr_mul (exi_115 : ∀ r v, has_value_at X r P v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : has_value_at X r P u) (hs : has_value_at X s P v) : has_value_at X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (exi_115 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (exi_115 _ _).1 hs
  exact (exi_115 _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem has_value_at_add (exi_115 : ∀ r v, has_value_at X r P v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : has_value_at X r P u) (hs : has_value_at X s P v) : has_value_at X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (exi_115 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (exi_115 _ _).1 hs
  exact (exi_115 _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem has_value_at_prod (exi_115 : ∀ r v, has_value_at X r P v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, has_value_at X (r i) P (v i)) :
    has_value_at X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (exi_115 _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact residue_congr_mul exi_115 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem place_val_linear_combination (exi_115 : ∀ r v, has_value_at X r P v ↔ ∃ h : r ∈ exists_column_choice_for_det_product q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, has_value_at X (r i) P (v i)) :
    has_value_at X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (exi_115 _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact has_value_at_add exi_115 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end prime_set_field_property

theorem prime_set_field_property : field_size_condition_1 := by
  intro hPi h_subset_62 h_loc_16063 K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, exi_115⟩ := h_subset_62 ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have has_deriv_at_radial_eval : ∀ l, has_value_at X (D l (derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (h_loc_16063 K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, has_value_at X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := prime_set_field_property.place_val_linear_combination exi_115 Finset.univ
    (fun l => z l * D l (derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => prime_set_field_property.residue_congr_mul exi_115 (hz l) (has_deriv_at_radial_eval l)
  have height_bound_prod := prime_set_field_property.residue_congr_mul exi_115
    (prime_set_field_property.has_value_at_prod exi_115 Finset.univ z w fun i _ => hz i) hh
  have exists_det_difference_representation : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have local_valuation_transfer_of_variable_family : ∑ l, z l * D l (derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * exists_common_source_indices D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, exists_det_difference_representation l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [local_valuation_transfer_of_variable_family] at hsum
  have h_loc_5482 := prime_set_field_property.has_value_at_unique exi_115 hsum height_bound_prod
  have eva_108 : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / omit_coordinate l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), omit_coordinate]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, h_loc_5482, mul_div_cancel_left₀ _ eva_108]

end w_arith.uniform_bombieri_lang
