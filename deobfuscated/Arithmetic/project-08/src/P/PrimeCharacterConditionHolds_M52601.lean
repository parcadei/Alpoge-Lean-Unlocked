module
public import P.IsotropicVectorsModOddPrime_M54281

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix Polynomial
open scoped MatrixGroups

private lemma card_quadratic_roots_le_two_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α β γ : F) (h : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) :
    (Finset.univ.filter fun t : F => α * t ^ 2 + β * t + γ = 0).card ≤ 2 := by
  set P : F[X] := C α * X ^ 2 + C β * X + C γ with hP
  have hP0 : P ≠ 0 := by
    intro h0
    apply h
    have h2 := congrArg (fun P : F[X] => P.coeff 2) h0
    have h1 := congrArg (fun P : F[X] => P.coeff 1) h0
    have h_loc_23187 := congrArg (fun P : F[X] => P.coeff 0) h0
    simp [hP, coeff_X, coeff_C] at h2 h1 h_loc_23187
    exact ⟨h2, h1, h_loc_23187⟩
  calc (Finset.univ.filter fun t : F => α * t ^ 2 + β * t + γ = 0).card
      ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
        simp [hP, ht]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ 2 := natDegree_quadratic_le

private lemma card_conic_linear_intersection_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (j₀ j₁ j₂ k a b c : F) (hD : j₀ ^ 2 + j₁ * j₂ ≠ 0) (hk : k ≠ 0)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun v : F × F =>
      -j₂ * v.1 ^ 2 + 2 * j₀ * v.1 * v.2 + j₁ * v.2 ^ 2 = k ∧ a * v.1 + b = c * v.2).card ≤ 2 := by
  by_cases hc : c = 0
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by tauto
      have : (Finset.univ.filter fun v : F × F =>
          -j₂ * v.1 ^ 2 + 2 * j₀ * v.1 * v.2 + j₁ * v.2 ^ 2 = k ∧ a * v.1 + b = c * v.2) = ∅ := by
        ext v
        simp [ha, hc, hb]
      rw [this, Finset.card_empty]
      exact Nat.zero_le 2
    refine le_trans (Finset.card_le_card_of_injOn (fun v : F × F => v.2) ?_ ?_)
      (card_quadratic_roots_le_two_1 (j₁ * a ^ 2) (-2 * j₀ * a * b) (-j₂ * b ^ 2 - k * a ^ 2) ?_)
    · intro v wed_100
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at wed_100 ⊢
      obtain ⟨hq, hl⟩ := wed_100
      rw [hc, zero_mul] at hl
      linear_combination a ^ 2 * hq + (-j₂ * (b - a * v.1) - 2 * j₀ * a * v.2) * hl
    · intro v wed_100 w hw hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at wed_100 hw
      have h1 : a * v.1 = a * w.1 := by
        have := wed_100.2; have := hw.2; rw [hc] at *; linear_combination wed_100.2 - hw.2
      exact Prod.ext (mul_left_cancel₀ ha h1) hvw
    · rintro ⟨hα, hβ, hγ⟩
      by_cases hb : b = 0
      · subst hb
        exact hk (by simpa [ha] using hγ)
      · have degree_budget : j₀ = 0 := by
          have : (2 * a * b) * j₀ = 0 := by linear_combination -hβ
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero h2 ha) hb)
        have hj₁ : j₁ = 0 := (mul_eq_zero.1 hα).resolve_right (pow_ne_zero 2 ha)
        exact hD (by simp [degree_budget, hj₁])
  · refine le_trans (Finset.card_le_card_of_injOn (fun v : F × F => v.1) ?_ ?_)
      (card_quadratic_roots_le_two_1 (-j₂ * c ^ 2 + 2 * j₀ * a * c + j₁ * a ^ 2)
        (2 * j₀ * b * c + 2 * j₁ * a * b) (j₁ * b ^ 2 - k * c ^ 2) ?_)
    · intro v wed_100
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at wed_100 ⊢
      obtain ⟨hq, hl⟩ := wed_100
      linear_combination c ^ 2 * hq + (2 * j₀ * c * v.1 + j₁ * (a * v.1 + b + c * v.2)) * hl
    · intro v wed_100 w hw hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at wed_100 hw
      have h1 : c * v.2 = c * w.2 := by
        rw [← wed_100.2, ← hw.2]; simp only at hvw; rw [hvw]
      exact Prod.ext hvw (mul_left_cancel₀ hc h1)
    · rintro ⟨hα, hβ, hγ⟩
      by_cases hb : b = 0
      · subst hb
        exact hk (by simpa [hc] using hγ)
      · have hl : j₀ * c + j₁ * a = 0 := by
          have : (2 * b) * (j₀ * c + j₁ * a) = 0 := by linear_combination hβ
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 hb)
        have : (j₀ ^ 2 + j₁ * j₂) * c ^ 2 = 0 := by
          linear_combination (-j₁) * hα + (j₀ * c + j₁ * a) * hl
        exact mul_ne_zero hD (pow_ne_zero 2 hc) this

private lemma commuting_first_column {F : Type*} [CommRing F] {g J : Matrix (Fin 2) (Fin 2) F}
    (h : g * J = J * g) :
    g 0 0 * J 0 0 + g 0 1 * J 1 0 = J 0 0 * g 0 0 + J 0 1 * g 1 0 ∧
      g 1 0 * J 0 0 + g 1 1 * J 1 0 = J 1 0 * g 0 0 + J 1 1 * g 1 0 := by
  have h_loc_19828 := congrFun (congrFun h 0) 0
  have hlo_156 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_loc_19828 hlo_156
  exact ⟨h_loc_19828, hlo_156⟩

private lemma anticommuting_first_column {F : Type*} [CommRing F] {g J : Matrix (Fin 2) (Fin 2) F}
    (h : g * J = -(J * g)) :
    g 0 0 * J 0 0 + g 0 1 * J 1 0 = -(J 0 0 * g 0 0 + J 0 1 * g 1 0) ∧
      g 1 0 * J 0 0 + g 1 1 * J 1 0 = -(J 1 0 * g 0 0 + J 1 1 * g 1 0) := by
  have h_loc_19828 := congrFun (congrFun h 0) 0
  have hlo_156 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at h_loc_19828 hlo_156
  exact ⟨h_loc_19828, hlo_156⟩

theorem prime_character_condition_holds : prime_character_condition := by
  intro p _ hp J trace_bound_of_entry_bounds dif_105 hlo_156 a b c habc
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h_loc_5274 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
    linear_combination trace_bound_of_entry_bounds
  have hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0 := by
    intro h
    apply dif_105
    rw [Matrix.det_fin_two, h_loc_5274]
    linear_combination -h
  have h_loc_19718 : ∀ g : SL(2, ZMod p), g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fun g => by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  set line : SL(2, ZMod p) → Prop := fun g => a * g 0 0 + b = c * g 1 0 with h_loc_17868
  have hA : (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = J * g.1 ∧ line g).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => (g 0 0, g 1 0)) ?_ ?_)
      (card_conic_linear_intersection_le h2 (J 0 0) (J 0 1) (J 1 0) (-J 1 0) a b c hD (neg_ne_zero.2 hlo_156) habc)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, h_loc_17868] at hg ⊢
      obtain ⟨symplectic_entry_eq_dot_product, frame_sub_ne_zero⟩ := commuting_first_column hg.1
      rw [h_loc_5274] at frame_sub_ne_zero
      refine ⟨?_, hg.2⟩
      linear_combination g 0 0 * frame_sub_ne_zero - g 1 0 * symplectic_entry_eq_dot_product - J 1 0 * h_loc_19718 g
    · intro g hg g' hg' hgg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨symplectic_entry_eq_dot_product, frame_sub_ne_zero⟩ := commuting_first_column hg.1
      obtain ⟨h_loc_15870, h_loc_20374⟩ := commuting_first_column hg'.1
      have hei_103 : g 0 1 = g' 0 1 := mul_right_cancel₀ hlo_156 (by
        linear_combination symplectic_entry_eq_dot_product - h_loc_15870 + J 0 1 * hgg.2)
      have h_loc_4044 : g 1 1 = g' 1 1 := mul_right_cancel₀ hlo_156 (by
        linear_combination frame_sub_ne_zero - h_loc_20374 + J 1 0 * hgg.1 + (J 1 1 - J 0 0) * hgg.2)
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [hgg.1, hei_103, hgg.2, h_loc_4044]
  have hB : (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = -(J * g.1) ∧ line g).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => (g 0 0, g 1 0)) ?_ ?_)
      (card_conic_linear_intersection_le h2 (J 0 0) (J 0 1) (J 1 0) (J 1 0) a b c hD hlo_156 habc)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, h_loc_17868] at hg ⊢
      obtain ⟨symplectic_entry_eq_dot_product, frame_sub_ne_zero⟩ := anticommuting_first_column hg.1
      rw [h_loc_5274] at frame_sub_ne_zero
      refine ⟨?_, hg.2⟩
      linear_combination J 1 0 * h_loc_19718 g - g 0 0 * frame_sub_ne_zero + g 1 0 * symplectic_entry_eq_dot_product
    · intro g hg g' hg' hgg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨symplectic_entry_eq_dot_product, frame_sub_ne_zero⟩ := anticommuting_first_column hg.1
      obtain ⟨h_loc_15870, h_loc_20374⟩ := anticommuting_first_column hg'.1
      have hei_103 : g 0 1 = g' 0 1 := mul_right_cancel₀ hlo_156 (by
        linear_combination symplectic_entry_eq_dot_product - h_loc_15870 - 2 * J 0 0 * hgg.1 - J 0 1 * hgg.2)
      have h_loc_4044 : g 1 1 = g' 1 1 := mul_right_cancel₀ hlo_156 (by
        linear_combination frame_sub_ne_zero - h_loc_20374 - J 1 0 * hgg.1 - (J 1 1 + J 0 0) * hgg.2)
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [hgg.1, hei_103, hgg.2, h_loc_4044]
  calc ((special_linear_fiber J).filter fun g => a * g 0 0 + b = c * g 1 0).card
      ≤ ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = J * g.1 ∧ line g) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = -(J * g.1) ∧ line g)).card := by
        apply Finset.card_le_card
        intro g hg
        simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h_loc_17868]
        tauto
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 4 := by omega

end w_arith.Variants_1.is_surjective_mod_prime
