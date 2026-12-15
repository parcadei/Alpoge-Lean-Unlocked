import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive SubmoduleMetricRelation (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) (G : Finset W) (D : is_metric_interpolant K) :
    Submodule K W → is_metric_interpolant K → ℝ → Prop
  | bot : SubmoduleMetricRelation L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : is_metric_interpolant K} {r : ℝ} {w : W} {M : is_metric_interpolant K} : SubmoduleMetricRelation L Ω B G D A c r →
      SiegelGeneratorStep L Ω G A w M → SubmoduleMetricRelation L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem finrank_sup_span_singleton_1 {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v wed_100
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp wed_100.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ wed_100.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem intermediate_field_polynomial_bound_3 : intermediate_polynomial_restriction := by
  intro special_linear h_arg_5645 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D hlo_136
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, SubmoduleMetricRelation L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have eva_108 : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, h_lt_62, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have h_loc_25188 : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_lt_62))
        intro v wed_100
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem wed_100 (A.smul_mem _ h_lt_62), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := finrank_sup_span_singleton_1 h_loc_25188
      rw [hsup, hA] at hr
      obtain ⟨c, r, wed_100⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (special_linear L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 hlo_136 h_loc_25188
      exact ⟨_, _, hsup ▸ wed_100.step hM⟩
  have hinv : ∀ {A c r}, SubmoduleMetricRelation L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      SubmoduleMetricRelation L Ω B G D A₀ c₀ r₀ ∧ SiegelGeneratorStep L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step wed_100 hs => exact Or.inr ⟨_, _, _, _, _, wed_100, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, SiegelGeneratorStep L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', SubmoduleMetricRelation L Ω B G D A c r →
      SubmoduleMetricRelation L Ω B G D A c' r' → ParameterIdentities L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨ParameterIdentities.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := finrank_sup_span_singleton_1 s₁.1
    have rea_104 := finrank_sup_span_singleton_1 s₂.1
    rw [← heq] at rea_104
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (special_linear L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl), ?_⟩
      rw [e, ParameterIdentities.both hB (hM.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl) (hM.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl)]
    have h_le_3549 : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have h_loc_10168 : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have h_le_2848 : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have h_le_7261 : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, h_arg_7331, h_arg_4246⟩ := SetLike.not_le_iff_exists.mp h_le_2848
    obtain ⟨finite_index_system_data, h_arg_10216, h_arg_11846⟩ := SetLike.not_le_iff_exists.mp h_le_7261
    have h_loc_9281 : A₁ ⊔ K ∙ finite_index_system_data = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_le_3549 ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_loc_10168 h_arg_10216)))
      (by rw [finrank_sup_span_singleton_1 h_arg_11846]; omega)
    have h_loc_21821 : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_loc_10168 ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_le_3549 h_arg_7331)))
      (by rw [finrank_sup_span_singleton_1 h_arg_4246]; omega)
    have h_loc_694 : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le h_le_3549 h_loc_10168)
      (h_loc_9281 ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_arg_10216) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [h_loc_694] at hdim
    have h_loc_7010 : u₁ ∉ A₁ ⊓ A₂ := fun h => h_arg_4246 h.2
    have h_loc_4735 : finite_index_system_data ∉ A₁ ⊓ A₂ := fun h => h_arg_11846 h.1
    have integral_finset : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_arg_7331))
      (by rw [finrank_sup_span_singleton_1 h_loc_7010]; omega)
    have finite_group_eq : A₁ ⊓ A₂ ⊔ K ∙ finite_index_system_data = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr h_arg_10216))
      (by rw [finrank_sup_span_singleton_1 h_loc_4735]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (special_linear L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 hlo_136 h_loc_7010
    obtain ⟨N₂, t₂⟩ := (special_linear L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) finite_index_system_data).1 hlo_136 (by rw [integral_finset]; exact h_arg_11846)
    obtain ⟨N₃, t₃⟩ := (special_linear L Ω K t x ht hx W G (A₁ ⊓ A₂) finite_index_system_data).1 hlo_136 h_loc_4735
    obtain ⟨N₄, t₄⟩ := (special_linear L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ finite_index_system_data) u₁).1 hlo_136 (by rw [finite_group_eq]; exact h_arg_4246)
    obtain ⟨hS, hBe⟩ := h_arg_5645 L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ finite_index_system_data N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have tez_100 := v₀.step t₁
    rw [integral_finset] at tez_100
    have twm_100 := v₀.step t₃
    rw [finite_group_eq] at twm_100
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ tez_100
    obtain ⟨exists_square_decomposition_of_quartic, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ twm_100
    rw [integral_finset] at t₂
    rw [finite_group_eq] at t₄
    have m1 := (special_linear L Ω K t x ht hx W G A₁ w₁).2 M₁ finite_index_system_data N₂ s₁ t₂ h_loc_9281.symm
    have dot_product_singleton_words := (special_linear L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, h_loc_21821])
    have L1 : ParameterIdentities L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl)
    have L2 : ParameterIdentities L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := exists_square_decomposition_of_quartic.add (dot_product_singleton_words.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl)
    have period_coordinate_list : ParameterIdentities L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := ParameterIdentities.rfl.add (hS.polynomial_expression_bound_map_of_monomials.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at period_coordinate_list
    refine ⟨L1.trans (period_coordinate_list.trans L2.symm), ?_⟩
    have evr_100 : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := ParameterIdentities.both hB (m1.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl) (m1.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl)
    have blm_100 : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := ParameterIdentities.both hB (dot_product_singleton_words.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl) (dot_product_singleton_words.fg_adjoin_and_is_transcendence_basis ParameterIdentities.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := ParameterIdentities.both hB hS.polynomial_expression_bound_map_of_monomials ParameterIdentities.rfl
    rw [e1, e2, evr_100, blm_100]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr h_loc_16502 using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨hlo_136, ?_, ?_⟩⟩
  · rcases hinv (h_loc_16502 ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (h_loc_16502 (A ⊔ K ∙ w)) ((h_loc_16502 A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.fg_adjoin_and_is_transcendence_basis (ParameterIdentities.rfl : ParameterIdentities L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
