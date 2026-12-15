module

public import P.ProjectiveWeightedValue_M69870
public import P.FrameMatrixMulApplyMono_M88880
public import P.ExistsBoundedIndexSpanningFamily_M22129
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem joint_uniformization_option {τ : ℝ} {M : ℕ} [NeZero M] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod M)
    (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458) (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (hV : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, Loc (V (some (.inl a))) ∧ observable_relation (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ observable_relation (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : prime_power_residue_condition_1 τ E V) (v' : ℤ)
    (h_loc_1740 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      exists_uniform_adjoint_residual_bound X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : characteristic_locus → σ₀ → ZMod (p ^ n)) (R₁ : characteristic_locus → σ₁ → ZMod (p ^ n)) (R₂ : characteristic_locus → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (Z₀ : characteristic_locus → h_arg_11094) (Z₁ : characteristic_locus → h_arg_10458) (Z₂ : characteristic_locus → ZMod M),
      siegel_uniformization_1 (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      siegel_uniformization_1 (fun ω α => E'' α ω) ∧
      siegel_uniformization_1 (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E none (some (.inr j)) s α ω ≠
        row_transvection E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      observable_relation (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (exi_114 T₁ R₁) ∧
      observable_relation (exi_114 T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      observable_relation (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      observable_relation (fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have h_loc_24996 : ∀ {Γ : Type} {Z : characteristic_locus → Γ} {V' : characteristic_locus → ℤ}, observable_relation V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => h_loc_24996 (h_ne_zero_1096 a).2
  choose g₁ hg₁ using fun b' => h_loc_24996 (hV₁ b').2
  have h_le_4907 : 0 ≤ τ := le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.frame_weight_nonneg _) (hE.2 none)
  have exists_linear_derivation_matrix : ∀ B C : characteristic_locus → Prop, thi_100 (fun ω => B ω ∨ C ω) ≤ thi_100 B + thi_100 C :=
    fun B C => Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover fun ω hB hC h => h.elim hB hC
  have h_loc_8237 : ∀ {A B C D : Type} {Z₁ : characteristic_locus → A} {Z₂ : characteristic_locus → B} {Y₁ : characteristic_locus → C} {Y₂ : characteristic_locus → D},
      observable_relation Z₁ Y₁ → observable_relation Z₂ Y₂ → observable_relation (exi_114 Z₁ Z₂) (exi_114 Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have h_loc_160 : ∀ {A B C : Type} {Z₁ : characteristic_locus → A} {Z₂ : characteristic_locus → B} {Z₃ : characteristic_locus → C},
      observable_relation Z₁ Z₂ → observable_relation Z₂ Z₃ → observable_relation Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set sequence_index_bound := valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have h_loc_24844 : ∀ ω, sequence_index_bound ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, valuation_of_directional_difference, hg₁ j ω]
  have h_mem_1021 : siegel_uniformization_1 fun ω => (sequence_index_bound ω, T₀ ω, T₁ ω) := by
    let split_variable_equiv : ZMod M × h_arg_11094 × h_arg_10458 ≃ ZMod M × h_arg_11094 × h_arg_10458 :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (sequence_index_bound ω, T₀ ω, T₁ ω)) = fun ω => split_variable_equiv (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [split_variable_equiv, h_loc_24844 ω]
    rw [e]
    exact siegel_uniformization_comp_equiv h_loc_732 split_variable_equiv
  have h_loc_20694 : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.exi_114 hE.1.1 h_loc_732.1
  obtain ⟨R, h_loc_7275, h_integrable_31⟩ :=
    Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) h_loc_20694
  have h_loc_1991 : observable_relation (fun ω => (sequence_index_bound ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [h_loc_24844, hX, h0, h1]
  have h_loc_7534 : Indep (fun ω => (sequence_index_bound ω, T₀ ω, T₁ ω)) R := Indep.mono h_integrable_31.symm h_loc_1991 (random_variable_relation_refl R)
  have hU : siegel_uniformization_1 (exi_114 (fun ω => (sequence_index_bound ω, T₀ ω, T₁ ω)) R) := uniform_pair_iff.2 ⟨h_mem_1021, h_loc_7275, h_loc_7534⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : characteristic_locus → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : characteristic_locus → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : characteristic_locus → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : siegel_uniformization_1 (exi_114 (exi_114 sequence_index_bound R₂) (exi_114 (exi_114 T₀ R₀) (exi_114 T₁ R₁))) := by
    let component_mul_projection_apply : (ZMod M × h_arg_11094 × h_arg_10458) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (h_arg_11094 × (σ₀ → ZMod (p ^ n))) × (h_arg_10458 × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact siegel_uniformization_comp_equiv hU component_mul_projection_apply
  obtain ⟨hP₂, h_arg_12543, hi₂⟩ := uniform_pair_iff.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := uniform_pair_iff.1 h_arg_12543
  obtain ⟨h_loc_4388, h_arg_1211, h_arg_5918⟩ := uniform_pair_iff.1 hP₂
  obtain ⟨h_arg_13358, h_arg_13667, hi₀'⟩ := uniform_pair_iff.1 hP₀
  obtain ⟨h_arg_4325, h_loc_3733, h_ne_zero_282⟩ := uniform_pair_iff.1 hP₁
  obtain ⟨E₀, h_loc_16118⟩ : ∃ E₀ : characteristic_locus → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, h_loc_9427⟩ : ∃ E₁ : characteristic_locus → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨polynomial_integrality_principle, h_loc_24591⟩ : ∃ polynomial_integrality_principle : characteristic_locus → ZMod (p ^ n),
      polynomial_integrality_principle = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨infinite_place_bounds_1, h_ne_zero_697⟩ : ∃ infinite_place_bounds_1 : h_arg_11094 → σ₀ → ZMod (p ^ n), infinite_place_bounds_1 = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : h_arg_10458 → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨h_arg_10920, h_le_6337⟩ : ∃ h_arg_10920 : ZMod M → ZMod (p ^ n), h_arg_10920 = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have h_loc_2542 : siegel_uniformization_1 E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_loc_16118]
    exact hE.1.comp (prime_condition_of_surjective f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have h_loc_12499 : siegel_uniformization_1 E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_loc_9427]
    exact hE.1.comp (prime_condition_of_surjective f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have h_loc_13091 : siegel_uniformization_1 polynomial_integrality_principle := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [h_loc_24591]
    exact hE.1.comp (prime_condition_of_surjective f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have h_loc_6163 : thi_100 (fun ω => E₀ ω ≠ infinite_place_bounds_1 (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun ω h => ?_) (le_trans (measure_finset_union_le_sum Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ derivation_residue_set (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [h_loc_16118, h_ne_zero_697]; simp only [hc a (Finset.mem_univ a), derivation_residue_set, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, thi_100 (fun ω => E (some (.inl a)) ω ≠ derivation_residue_set (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : thi_100 (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun ω h => ?_) (le_trans (measure_finset_union_le_sum Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ derivation_residue_set (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [h_loc_9427, hκ₁]; simp only [hc b (Finset.mem_univ b), derivation_residue_set, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, thi_100 (fun ω => E (some (.inr b)) ω ≠ derivation_residue_set (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_mem_1985 : thi_100 (fun ω => polynomial_integrality_principle ω ≠ h_arg_10920 (sequence_index_bound ω)) ≤ 3 * τ := by
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono (B := fun ω => E none ω ≠ derivation_residue_set (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ derivation_residue_set (p ^ n) (V (some (.inr j))) ω ∨
        exists_uniform_adjoint_residual_bound sequence_index_bound ω ≠ exists_uniform_adjoint_residual_bound X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have spe_100 : (((sequence_index_bound ω).val : ℤ) : ZMod (p ^ n)) =
          ((exists_uniform_adjoint_residual_bound X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [h_loc_24591, h_le_6337]
      simp only
      rw [h1, h2, spe_100, hV]
      simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound]
      push_cast
      ring
    · refine le_trans (exists_linear_derivation_matrix _ _) (le_trans (add_le_add le_rfl (exists_linear_derivation_matrix _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨h_arg_10116, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := frame_error_of_uniformization h_arg_4325 h_loc_3733 h_ne_zero_282 κ₁ h_loc_12499 hτ₁
  obtain ⟨h_arg_2864, Z₀, h_mem_1062, hf₀, hb₀, hp₀⟩ := frame_error_of_uniformization h_arg_13358 h_arg_13667 hi₀' infinite_place_bounds_1 h_loc_2542 h_loc_6163
  obtain ⟨h_arg_2170, Z₂, h_loc_15828, h_le_4646, hbL, hpL⟩ := frame_error_of_uniformization h_loc_4388 h_arg_1211 h_arg_5918 h_arg_10920 h_loc_13091 h_mem_1985
  obtain ⟨E'', h_loc_129⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => h_arg_2170 ω - (v' : ZMod (p ^ n)) * h_arg_10116 ω j)
      (Sum.elim (fun a ω => h_arg_2864 ω a) (fun b ω => h_arg_10116 ω b)) := ⟨_, rfl⟩
  have h_loc_1323 : ∀ ω, E'' none ω = h_arg_2170 ω - (v' : ZMod (p ^ n)) * h_arg_10116 ω j := fun ω => by rw [h_loc_129]; rfl
  have h_loc_1940 : ∀ a ω, E'' (some (.inl a)) ω = h_arg_2864 ω a := fun a ω => by rw [h_loc_129]; rfl
  have number_field_polynomial_4 : ∀ b ω, E'' (some (.inr b)) ω = h_arg_10116 ω b := fun b ω => by rw [h_loc_129]; rfl
  have hlo_102 : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = h_arg_2170 ω := fun ω => by
    rw [h_loc_1323, number_field_polynomial_4]; ring
  have h_loc_12460 : Indep (exi_114 h_arg_2864 Z₀) (exi_114 h_arg_10116 Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have h_loc_20782 : Indep (exi_114 h_arg_2170 Z₂) (exi_114 (exi_114 h_arg_2864 Z₀) (exi_114 h_arg_10116 Z₁)) := Indep.mono hi₂ h_le_4646 (h_loc_8237 hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact h_loc_7275
  · rw [hR₂, hR₀, hR₁]; exact h_integrable_31.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : siegel_uniformization_1 (exi_114 h_arg_2170 (exi_114 h_arg_2864 h_arg_10116)) :=
      uniform_pair_iff.2 ⟨siegel_uniformization_fst_of_prod_1 h_loc_15828, uniform_pair_iff.2 ⟨siegel_uniformization_fst_of_prod_1 h_mem_1062, siegel_uniformization_fst_of_prod_1 hu₁,
        Indep.mono h_loc_12460 (observable_relation_prime_power_zero_one h_arg_2864 Z₀) (observable_relation_prime_power_zero_one h_arg_10116 Z₁)⟩,
        Indep.mono h_loc_20782 (observable_relation_prime_power_zero_one h_arg_2170 Z₂) (h_loc_8237 (observable_relation_prime_power_zero_one h_arg_2864 Z₀) (observable_relation_prime_power_zero_one h_arg_10116 Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ exi_114 h_arg_2170 (exi_114 h_arg_2864 h_arg_10116) := by
      funext ω α
      rcases α with _ | s
      · simp [g, h_loc_1323]
      · rcases s with a' | b'
        · simp [g, h_loc_1940]
        · simp [g, number_field_polynomial_4]
    rw [e]
    exact hW.comp (prime_condition_of_surjective g hg)
  · simp only [hlo_102]
    simp only [h_loc_1940, number_field_polynomial_4]
    exact uniform_pair_iff.2 ⟨h_loc_15828, uniform_pair_iff.2 ⟨h_mem_1062, hu₁, h_loc_12460⟩, h_loc_20782⟩

  · intro s α
    have h_loc_19329 : ∀ ω, polynomial_integrality_principle ω = h_arg_10920 (sequence_index_bound ω) → h_arg_2170 ω = h_arg_10920 (sequence_index_bound ω) → E₀ ω = infinite_place_bounds_1 (T₀ ω) → h_arg_2864 ω = infinite_place_bounds_1 (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → h_arg_10116 ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 abv_100 β
      rcases β with _ | a | b
      · rw [h_loc_1323, h2, ← h1, abv_100, ← h5, h_loc_24591, h_loc_9427]
        ring
      · rw [h_loc_1940, h4, ← h3, h_loc_16118]
      · rw [number_field_polynomial_4, abv_100, ← h5, h_loc_9427]
    have h_loc_20222 : ∀ ω, (∀ β, E'' β ω = E β ω) → row_transvection E none (some (.inr j)) s α ω =
        row_transvection E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [row_transvection, Function.update_apply]
      split_ifs <;> simp only [h]
    calc thi_100 (fun ω => row_transvection E none (some (.inr j)) s α ω ≠ row_transvection E'' none (some (.inr j)) s α ω)
        ≤ thi_100 (fun ω => polynomial_integrality_principle ω ≠ h_arg_10920 (sequence_index_bound ω) ∨ h_arg_2170 ω ≠ h_arg_10920 (sequence_index_bound ω) ∨ E₀ ω ≠ infinite_place_bounds_1 (T₀ ω) ∨
            h_arg_2864 ω ≠ infinite_place_bounds_1 (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ h_arg_10116 ω ≠ κ₁ (T₁ ω)) :=
          Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (h_loc_20222 ω (h_loc_19329 ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (exists_linear_derivation_matrix _ _) (add_le_add h_mem_1985 (le_trans (exists_linear_derivation_matrix _ _) (add_le_add hpL
            (le_trans (exists_linear_derivation_matrix _ _) (add_le_add h_loc_6163 (le_trans (exists_linear_derivation_matrix _ _) (add_le_add hp₀
              (le_trans (exists_linear_derivation_matrix _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) h_le_4907
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) h_le_4907
          nlinarith
  · simp only [number_field_polynomial_4]
    exact hf₁
  · simp only [number_field_polynomial_4]
    exact hb₁
  · simp only [hlo_102, h_loc_1940]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := h_le_4646 ω ω' (by simp only [exi_114, h1, h2])
    have b := hf₀ ω ω' (by simp only [exi_114, h3, h4])
    simp only [exi_114, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [hlo_102, h_loc_1940]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [exi_114, h1, h2])
    have b := hb₀ ω ω' (by simp only [exi_114, h3, h4])
    simp only [exi_114, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end com_125
