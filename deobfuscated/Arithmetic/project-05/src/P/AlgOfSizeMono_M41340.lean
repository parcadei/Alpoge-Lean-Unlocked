module
public import P.GrowthDualityHypotheses_M48503
public import P.AuxiliaryFamilyOfCardBound_M45517
public import P.EffectiveFormBoundMono_M94007
public import P.QuotOfSizeMono_M39874
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.NatAbsCoeffLeOfUnitTorusBound_M68039

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem iterate_le_majorant {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_loc_21843, hj⟩ := blo_104
  obtain ⟨-, -, -, hmono, -, -, -, -, h_arg_9560, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G h_loc_21843
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump_1 G b' := h_arg_9560 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem algebraic_size_under_embedding {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : Exceptional_1 e fun _ : Unit => t) : Alg_102 e u t := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := ht
  have h_loc_25116 := (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, h_loc_25116 h_loc_24104 _, ?_⟩
  · exact fun h => h_ne_zero_173 (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact h_loc_19150

private theorem alg_111 {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : Alg_102 e u t) : Alg_102 e' u t := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := ht
  exact ⟨H, h_ne_zero_173, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ τ e e' H H).1 he h_loc_24104, h_loc_19150⟩

private theorem exceptional_algebra_map {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : Exceptional_1 e fun _ : Unit => t) : Exceptional_1 e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := ht
  refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, h_loc_19150, map_zero]

theorem generation_number_field_valuation_condition : number_field_valuation_condition_17 := by
  intro G G' blo_104 hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu h_loc_99 homogeneous_pred hy h_loc_21743 W
  classical
  have h_loc_21843 := blo_104.1
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G h_loc_21843
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩, -, hr, -, h_le_6218, -⟩ := hD
  have h_loc_18103 : W = number_field_valuation_condition_17.theta_coordinate_products θ lam y := rfl
  have h_le_1564 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (h_loc_21843.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have h_loc_5346 : (g + 2) * (g + 2) ≤ G^[2] g := (h_arg_3746 1 g _ _ h2 h2).2.1
  have h_loc_21881 : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (h_arg_3746 2 g _ _ h_loc_5346 ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [h_le_1564]
    refine le_trans ?_ h_loc_21881
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp h_le_6218
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, Alg_102 m₀ u (W i) := by
    intro i
    refine alg_111 u hgm₀ ?_
    rcases i with _ | i | symmetric_lift_of_box
    · exact algebraic_size_under_embedding u (exceptional_algebra_map (B := C) ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩)
    · exact algebraic_size_under_embedding u (exceptional_algebra_map (B := C) (homogeneous_pred i))
    · exact h_loc_99 symmetric_lift_of_box
  obtain ⟨T₀, hind, log_height_le_of_size_bound⟩ := number_field_valuation_condition_17.auxiliary_family_of_card_bound hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have h_le_7038 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases eva_108 : T₀.Nonempty
  ·
    have h_loc_11165 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, log_height_linear_family, noe_100⟩ := number_field_valuation_condition_17.prime_power_window_coordinates h_loc_21843 hT S g θ hS C N p n o y lam w
      hN homogeneous_pred hy h_loc_21743 (G m₀) hgm h_loc_11165 T₀ eva_108 hind log_height_le_of_size_bound
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact iterate_le_majorant blo_104 (by norm_num) le_rfl
    refine ⟨h, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ h h).1 hA hb, log_height_linear_family, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := noe_100 F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (h_arg_3746 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := iterate_le_majorant blo_104 (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    subst eva_108
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := log_height_le_of_size_bound i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have h_ne_zero_298 : μ' ≠ 0 := fun h0 => h_ne_zero_173 (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have h_loc_6980 : Bounded_1 (G m₀) μ' := (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _
      have h_loc_20709 : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have h_loc_24996 : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [h_loc_24996]; exact h_loc_19150
      have h_loc_16328 : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact h_loc_20709)
        rwa [aeval_rename] at h
      exact Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2.log_height_root_le_1 μ' h_ne_zero_298 h_loc_6980 (x i) h_loc_16328
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have log_height_nat_cast_le_finrank_mul : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := h_le_7038.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have h_measurable_43 : G m₀ ≤ G^[4] b := (h_arg_3746 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (h_arg_3746 4 b _ _ h_measurable_43 h1).1
      have s2 := (h_arg_3746 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have mul_vec_eq_zero_of_det_ne_zero := (h_arg_3746 6 b _ _ s2' hd).2.1
      have h_le_6282 : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have determinant_product_equations_of_pos := (h_arg_3746 7 b _ _ h_le_6282 mul_vec_eq_zero_of_det_ne_zero).2.1
      exact determinant_product_equations_of_pos.trans (iterate_le_majorant blo_104 (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end Corollaries_1.LogCotangent_1
