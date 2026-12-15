module

public import P.SmallRangeSequence_M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldVolume_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {D : Type} [Fintype D] [DecidableEq D]

def swap_residue_equiv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem residue_swap_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    swap_residue_equiv h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem residue_swap_symm_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (swap_residue_equiv h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem residue_swap_fst_val {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (swap_residue_equiv h (a, u)).1.val = a.val := by
  rw [residue_swap_apply, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem residue_swap_symm_fst_val {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((swap_residue_equiv h).symm (x, u)).1.val = x.val := by
  rw [residue_swap_symm_apply, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def prod_fun_equiv {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def filtration_estimate_of_indep {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((prod_fun_equiv σ z.1).1, z.2), (prod_fun_equiv σ z.1).2)
  invFun y := ((prod_fun_equiv σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem uniformization_of_iterated_trace {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : characteristic_locus → D → α) (W : characteristic_locus → D → β) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ) (h : siegel_uniformization_1 (exi_114 (exi_114 X W) V)) :
    siegel_uniformization_1 (exi_114 (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h (filtration_estimate_of_indep (D := D) (Γ := Γ) σ)
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o => (filtration_estimate_of_indep (D := D) (Γ := Γ) σ (exi_114 (exi_114 X W) V o)).1)
    (E' := fun o => (filtration_estimate_of_indep (D := D) (Γ := Γ) σ (exi_114 (exi_114 X W) V o)).2) h1

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem finite_union_le_sum (A : D → characteristic_locus → Prop) : thi_100 (fun o => ∃ j, A j o) ≤ ∑ j, thi_100 (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold thi_100
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem uniform_tail_probability_le {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : characteristic_locus → ZMod q₂} (hE : siegel_uniformization_1 E) :
    thi_100 (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [FiniteMeasureModels.uniform_event_pullback_eq hE (fun u => ¬ u.val < q₁)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem moment_bound_of_distinct {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem exists_lower_modulus_encoding {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : mem_of_coordinate_extension D q₁ → Θ → mem_of_coordinate_extension D q₂),
      ∀ (X : characteristic_locus → mem_of_coordinate_extension D q₁) (W : characteristic_locus → Θ) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ), siegel_uniformization_1 (exi_114 (exi_114 X W) V) →
        siegel_uniformization_1 (exi_114 (fun o => f (X o) (W o)) V) ∧
          thi_100 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (swap_residue_equiv h (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_loc_22646
  refine ⟨uniformization_of_iterated_trace (swap_residue_equiv h) X W V h_loc_22646, ?_⟩
  have hW : siegel_uniformization_1 W := FiniteMeasureModels.uniformization_right (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_22646)
  have h_loc_6421 : ∀ j, siegel_uniformization_1 fun o => W o j := fun j => ((joint_iff_marginals_and_independence (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ thi_100 (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        locus_measure_mono fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (residue_swap_fst_val h _ _ hlt)⟩
    _ ≤ ∑ j, thi_100 (fun o => ¬ (W o j).val < q₁) := finite_union_le_sum _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => uniform_tail_probability_le h (h_loc_6421 j)
    _ = _ := moment_bound_of_distinct

theorem exists_upper_modulus_encoding {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : mem_of_coordinate_extension D q₂ → Θ → mem_of_coordinate_extension D q₁),
      ∀ (X : characteristic_locus → mem_of_coordinate_extension D q₂) (W : characteristic_locus → Θ) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ), siegel_uniformization_1 (exi_114 (exi_114 X W) V) →
        siegel_uniformization_1 (exi_114 (fun o => f (X o) (W o)) V) ∧
          thi_100 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((swap_residue_equiv h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_loc_22646
  refine ⟨uniformization_of_iterated_trace (swap_residue_equiv h).symm X W V h_loc_22646, ?_⟩
  have hX : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_22646)
  have h_loc_10274 : ∀ j, siegel_uniformization_1 fun o => X o j := fun j => ((joint_iff_marginals_and_independence (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ thi_100 (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        locus_measure_mono fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (residue_swap_symm_fst_val h _ _ hlt)⟩
    _ ≤ ∑ j, thi_100 (fun o => ¬ (X o j).val < q₁) := finite_union_le_sum _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => uniform_tail_probability_le h (h_loc_10274 j)
    _ = _ := moment_bound_of_distinct

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldVolume_1

end
