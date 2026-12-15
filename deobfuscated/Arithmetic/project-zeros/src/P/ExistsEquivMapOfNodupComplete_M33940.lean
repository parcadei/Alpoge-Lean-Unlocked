module

public import P.IntegerScaleCutoff_M33881

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open scoped NNReal

namespace EmbeddingLists

theorem exists_equiv_map_of_nodup_complete {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem exists_equiv_fin_map_univ_list (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  exists_equiv_map_of_nodup_complete _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_family_reindex_equiv (w : FlatUltrafilterModel L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : RationalUltrascale}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.scaled_measure_family sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, characteristic_locus → mem_of_coordinate_extension w.D ((fun _ => q) α)) :
    w.joint_coordinate_element J X = w.joint_coordinate_element (fun β => J (f β)) (fun β => X (f β)) := by
  unfold FlatUltrafilterModel.joint_coordinate_element prime_power_fiber_scaling_finset_sum
  rw [hf, List.map_map]
  rfl

end EmbeddingLists

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def galois_weight_function_1 {ν β : Type} [Fintype ν] (η : ℝ) (eval_sum_elim_eq_algebra_map_mul : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => eval_sum_elim_eq_algebra_map_mul n = b), distance_sq_extrapolation_bound η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem exists_threshold_for_logarithmic_scale (hl : galois_block_weight_integral_estimate L) (w₀ : FlatUltrafilterModel L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : FlatUltrafilterModel L), w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds → ∀ (sc : RationalUltrascale) (h : ℝ), GaloisScaleEstimate w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (eval_sum_elim_eq_algebra_map_mul : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => eval_sum_elim_eq_algebra_map_mul n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → eval_sum_elim_eq_algebra_map_mul n = eval_sum_elim_eq_algebra_map_mul n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.scaled_measure_family sc ((fun _ => q) n) fun τ' =>
        RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K (start n) (ψ n τ'))) h η,
      scaled_measure_bound w J (x ^ a) D (x ^ (-A)) →
      ∑ b, shifted_function_average (galois_prime_weight L) K₀ (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, interval_log_integral (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) +
          ∑ b, (interval_log_integral (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) *
              paired_integrals_eq_diagonal (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * interval_log_integral (Real.log x) (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, h_arg_6172⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := h_arg_6172 a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ eval_sum_elim_eq_algebra_map_mul hν hβ h_loc_11788 start num ψ hψ hnum h_loc_20390
    hstart hdisj D J blo_104
  obtain ⟨f, hf⟩ := EmbeddingLists.exists_equiv_fin_map_univ_list ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      galois_block_weight L η (fun α => eB (eval_sum_elim_eq_algebra_map_mul (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [galois_block_weight, galois_weight_function_1, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have h_loc_2605 : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (galois_block_weight L η (fun α => eB (eval_sum_elim_eq_algebra_map_mul (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (galois_weight_function_1 L η eval_sum_elim_eq_algebra_map_mul start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (eval_sum_elim_eq_algebra_map_mul (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => eval_sum_elim_eq_algebra_map_mul n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact h_loc_11788 _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => h_loc_20390 _ τ j) (fun α => hstart _)
    (fun α α' eva_108 hb τ h₁ h₂ => hdisj _ _ (fun e => eva_108 (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : siegel_uniformization_1 fun o (n : ν) => X (f.symm n) o :=
        FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → characteristic_locus → mem_of_coordinate_extension w.D q) (f.symm_apply_apply α)
      have e := EmbeddingLists.galois_family_reindex_equiv w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact blo_104 _ hY)
  rw [h_loc_2605 (fun F => shifted_function_average (galois_prime_weight L) K₀ (Real.log x) F), h_loc_2605 (fun F => interval_log_integral (Real.log x) F),
    h_loc_2605 (fun F => interval_log_integral (Real.log x) F * paired_integrals_eq_diagonal (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * interval_log_integral (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
