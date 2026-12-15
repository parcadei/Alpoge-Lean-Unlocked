module
public import Mathlib
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.BlockIndexing

open Ari_102 Ari_102.PrimeLocalAnalysis

open Classical in
private def fiber_choice {A B : Type} [Nonempty B] (ψ : B → A) (x : A × B) : B :=
  if x.1 ∈ Set.range ψ then Function.invFun ψ x.1 else x.2

private theorem injective_map_coefficient_condition {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) : padic_coefficient_condition (fiber_choice ψ) := by
  classical
  intro c
  have hlo_133 : Nat.card {x : A × B // fiber_choice ψ x = c} = Fintype.card A := by
    let φ : {x : A × B // fiber_choice ψ x = c} → A := fun x =>
      if x.1.1 ∈ Set.range ψ then ψ x.1.2 else x.1.1
    have hφ : Function.Bijective φ := by
      constructor
      · rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨a', b'⟩, hx'⟩ h
        by_cases ha : a ∈ Set.range ψ <;> by_cases ha' : a' ∈ Set.range ψ
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have hb : ψ b = ψ b' := h
          have hb' : b = b' := hψ hb
          have h1 : Function.invFun ψ a = c := by simpa [fiber_choice, ha] using hx
          have h2 : Function.invFun ψ a' = c := by simpa [fiber_choice, ha'] using hx'
          have h_loc_21736 : a = ψ c := by rw [← h1]; exact (Function.invFun_eq ha).symm
          have h2' : a' = ψ c := by rw [← h2]; exact (Function.invFun_eq ha').symm
          subst hb' h_loc_21736 h2'
          rfl
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : ψ b = a' := h
          exact absurd ⟨b, h'⟩ ha'
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = ψ b' := h
          exact absurd ⟨b', h'.symm⟩ ha
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = a' := h
          have hb : b = c := by simpa [fiber_choice, ha] using hx
          have hb' : b' = c := by simpa [fiber_choice, ha'] using hx'
          subst h' hb hb'
          rfl
      · intro a
        by_cases ha : a ∈ Set.range ψ
        · obtain ⟨b, rfl⟩ := ha
          have hc : fiber_choice ψ (ψ c, b) = c := by
            simp only [fiber_choice, Set.mem_range_self, ite_true]
            exact Function.leftInverse_invFun hψ c
          refine ⟨⟨(ψ c, b), hc⟩, ?_⟩
          simp [φ]
        · have hc : fiber_choice ψ (a, c) = c := by simp only [fiber_choice, ha, ↓reduceIte]
          refine ⟨⟨(a, c), hc⟩, ?_⟩
          simp only [φ, ha, ↓reduceIte]
    rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card]
  rw [hlo_133, Fintype.card_prod]

theorem exists_uniform_partial_inverse {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : characteristic_locus → A} (hG : siegel_uniformization_1 G) :
    ∃ V : characteristic_locus → B, siegel_uniformization_1 V ∧ ∀ ω, G ω ∈ Set.range ψ → ψ (V ω) = G ω := by
  classical
  obtain ⟨F, hF, hFG⟩ := exists_independent_subset_rank_bound B hG.1
  have h_loc_7251 : siegel_uniformization_1 (exi_114 G F) := uniform_pair_iff.2 ⟨hG, hF, hFG.symm⟩
  refine ⟨fiber_choice ψ ∘ exi_114 G F, h_loc_7251.comp (injective_map_coefficient_condition ψ hψ), fun ω hω => ?_⟩
  simp only [Function.comp, fiber_choice, hω, ↓reduceIte]
  exact Function.invFun_eq hω

theorem probability_outside_range {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : characteristic_locus → A} (hG : siegel_uniformization_1 G) :
    thi_100 (fun ω => G ω ∉ Set.range ψ) = 1 - (Fintype.card B : ℝ) / Fintype.card A := by
  classical
  have hcomp := FiniteMeasureModels.frame_predicate_rename hG.1 (fun a => a ∉ Set.range ψ) (s := Finset.univ)
    (fun ω => Finset.mem_univ _)
  rw [hcomp]
  simp only [hG.2, Finset.sum_const, nsmul_eq_mul]
  have hBA : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_injective ψ hψ
  have hA : 0 < Fintype.card A := lt_of_lt_of_le Fintype.card_pos hBA
  have hrange : (Finset.univ.filter fun a : A => a ∈ Set.range ψ).card = Fintype.card B := by
    have : (Finset.univ.filter fun a : A => a ∈ Set.range ψ) = Finset.univ.image ψ := by
      ext a
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ hψ, Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
    (fun a => a ∈ Set.range ψ)
  rw [hrange, Finset.card_univ] at hsplit
  have hcard : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) =
      (Fintype.card A : ℝ) - Fintype.card B := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    simp only [Nat.cast_add] at h
    linarith
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hfin : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) * (1 / Fintype.card A) =
      1 - (Fintype.card B : ℝ) / Fintype.card A := by
    rw [hcard]
    field_simp
  convert hfin using 4
  ext a
  simp

theorem exists_injective_fiber_selection {A Γ : Type} [Fintype A] [DecidableEq Γ] (f : A → Γ) (k : ℕ)
    (hk : ∀ γ, k ≤ Fintype.card {a // f a = γ}) :
    ∃ ψ : Γ × Fin k → A, Function.Injective ψ ∧ ∀ x, f (ψ x) = x.1 := by
  have h_loc_6245 : ∀ γ, Nonempty (Fin k ↪ {a // f a = γ}) := fun γ =>
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hk γ)
  let emb : ∀ γ, Fin k ↪ {a // f a = γ} := fun γ => (h_loc_6245 γ).some
  refine ⟨fun x => (emb x.1 x.2).1, ?_, fun x => (emb x.1 x.2).2⟩
  rintro ⟨γ, i⟩ ⟨γ', i'⟩ h
  have hγ : γ = γ' := by
    have h1 := (emb γ i).2
    have h2 := (emb γ' i').2
    simp only at h
    rw [← h1, ← h2, h]
  subst hγ
  have : emb γ i = emb γ i' := Subtype.ext h
  rw [(emb γ).injective this]

end ExtendedRiemannHypothesis_1.BlockNormalForm.BlockIndexing
