module
public import P.JacobianSystem_M69832
public import P.StableLiftFamilySucc_M78429

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33

theorem ideal_condition_mono_1 {g M s s' : ℕ} (hs : s ≤ s') (h : bombieri_lang_height_condition g M s) : bombieri_lang_height_condition g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, ideal_pair_compatibility s H F → ideal_pair_compatibility s' H F :=
    fun ⟨P, hP, hB, wed_100⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, wed_100⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem prime_power_window_sum (hT : GrowthDualityHypotheses) (R : ℕ → ℕ) :
    Num_100 fun b => projective_image_extension_degree_bound b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem computable_window_bound (hT : GrowthDualityHypotheses) (blo_104 : bombieri_lang_height_conjecture) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (degree_bound_sequence R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => projective_image_extension_degree_bound b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [degree_bound_sequence, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact blo_104 _ (blo_104 _ (blo_104 _ h₀))

theorem growth_bound_of_bombieri_lang (hT : GrowthDualityHypotheses) (blo_104 : bombieri_lang_height_conjecture) (h_loc_7392 : period_fraction_mem_generator_closure)
    (h_loc_24996 : jacobian_polynomial_family_condition) (hpres : polynomial_derivation_rank_condition) (h_loc_7251 : pair_of_lift_and_polynomial_growth) (hcone : framed_cone_of_lift_and_pair) (h_mem_816 : specialization_of_theta_locus_and_growth)
    (extended_function_family : jacobian_polynomial_relation_condition) (h_loc_2874 : polynomial_equation_condition) (h_loc_6955 : weighted_polynomial_condition) (hbelow : polynomial_product_bound_of_jacobian_system) : uniform_polynomial_bound_7 := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, computable_window_bound hT blo_104⟩
  have h₀ := prime_power_window_sum hT R
  have hR₀ : ∀ j, R j ≤ (fun b => projective_image_extension_degree_bound b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, projective_image_extension_degree_bound j ≤ (fun b => projective_image_extension_degree_bound b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold degree_bound_sequence
  generalize (fun b => projective_image_extension_degree_bound b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.jump_1
  have tendsto_coeff_sum_smul : ∀ G', (∀ b, G₀ b ≤ G' b) → polynomial_growth_condition_2 G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : StableLiftFamily (jump_1 G₀)^[99 ^ 0] polynomial_growth_condition_2 := fun G' h => tendsto_coeff_sum_smul G' fun b => (h₀.le_jump_of_two_iterate_bounds b).trans (by simpa using h b)
  have va : StableLiftFamily (jump_1 G₀)^[99 ^ 0] polynomial_specialization_condition_14 :=
    fun G' h => h_mem_816 _ G' ⟨h₀, fun b => by simpa using h b⟩ (tendsto_coeff_sum_smul _ fun _ => le_rfl)
  have fa := hH.stable_lift_family_succ 0 fun _ h => extended_function_family _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.stable_lift_family_succ 0 fun _ h => h_loc_7251 _ _ h (tt.at hH 0)
  have fn := hH.stable_lift_family_succ 1 fun _ h => h_loc_24996 _ _ h
  have pr := hH.stable_lift_family_succ 1 fun _ h => hpres h_loc_7392 _ _ h (tt.at hH 1)
  have co := hH.stable_lift_family_succ 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have matrix_transform_bound_mono_1 := hH.stable_lift_family_succ 1 fun _ h => h_loc_2874 _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (jump_1 G₀)^[99 ^ 2] b := fun b => by
    have h := hH.iterate_le_size_add_mul (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.le_jump_of_two_iterate_bounds b).trans h
  have re : growth_comparison_1 M₂ (jump_1 G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => ideal_condition_mono_1 ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (jump_1 G₀)^[99 ^ 2] (jump_1^[3] G₀) := hH.lift_iterate_of_prime_power_window 2 fun b =>
    (hH.iterate_pow_le_jump (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.iterate_jump_le_add 2 1 b)
  exact hbelow h_loc_6955 M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (matrix_transform_bound_mono_1.at hH 2)

end w_arith.AbelianHeights_1.PolynomialRelations_11
