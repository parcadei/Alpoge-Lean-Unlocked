module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem linear_substitution_rename_cast_succ {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : linear_substitution_1 lam (rename Fin.castSucc p) = p := by
  unfold linear_substitution_1
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem exists_uniform_bound_of_finite {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
    (hmono : ∀ a k k', k ≤ k' → Q k a → Q k' a) (h : ∀ a ∈ t, ∃ k, Q k a) :
    ∃ K, ∀ a ∈ t, Q K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b t hb ih =>
    obtain ⟨K, hK⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨k, hk⟩ := h b (Finset.mem_insert_self b t)
    refine ⟨max K k, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hmono _ _ _ (le_max_right _ _) hk
    · exact hmono _ _ _ (le_max_left _ _) (hK c hc)

private theorem pow_mul_mem_of_le_1 {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem intermediate_field_generation_3 : field_evaluation_condition_1 := by
  intro hsep hchar h_loc_8965 h_exists_135 n ρ finite_condition_of_radial_contraction hI
  classical
  obtain ⟨P, h_loc_2095, h_arg_14055⟩ := hchar n (Ideal.ofList (ρ ++ finite_condition_of_radial_contraction)) hI
  have hPprime : P.IsPrime := h_loc_2095.1.1
  have hIP : Ideal.ofList (ρ ++ finite_condition_of_radial_contraction) ≤ P := h_loc_2095.1.2
  obtain ⟨s, hs⟩ := h_loc_8965 n P hPprime h_arg_14055
  obtain ⟨σ, h_loc_19612, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ finite_condition_of_radial_contraction)) P h_loc_2095
  obtain ⟨complex_function_pairing, h_arg_12421, h_arg_14783, h_arg_10751, h_loc_5106, h_arg_7922, -⟩ := id hs
  have h_loc_654 : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left finite_condition_of_radial_contraction hf))
  obtain ⟨k, hk⟩ := exists_uniform_bound_of_finite ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => pow_mul_mem_of_le_1 hle h)
    (fun f hf => h_exists_135 n P s hs f (h_loc_654 f (List.mem_toFinset.1 hf)))
  have h_mem_1814 : ∀ e ∈ s.equations, linear_substitution_1 s.auxiliary_graph_polynomial e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact h_arg_12421
    · exact h_arg_14783 x hx
  obtain ⟨N, hN⟩ := exists_uniform_bound_of_finite
    (insert s.augmented_integer_poly (s.others.image s.successor_variable))
    (fun N e => (σ * linear_substitution_1 s.auxiliary_graph_polynomial e) ^ N ∈ Ideal.ofList (ρ ++ finite_condition_of_radial_contraction))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (h_mem_1814 e (by simpa [LeadingPolynomialData.equations] using he)))
  set M := pderiv (Fin.last n) s.augmented_integer_poly * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with h_loc_24320
  have hΔ : linear_substitution_1 s.auxiliary_graph_polynomial Δ =
      (linear_substitution_1 s.auxiliary_graph_polynomial (s.leading * s.denominator) ^ (k + 1) *
        (linear_substitution_1 s.auxiliary_graph_polynomial s.discriminant * linear_substitution_1 s.auxiliary_graph_polynomial M)) * σ := by
    simp only [h_loc_24320, map_mul, map_pow, linear_substitution_rename_cast_succ]
    ring
  have hderiv : linear_substitution_1 s.auxiliary_graph_polynomial (pderiv (Fin.last n) s.augmented_integer_poly) ∉ P := by
    intro h
    apply h_arg_7922
    rw [← complex_function_pairing.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ h_arg_12421) (P.mul_mem_left _ h)
  have h_loc_7442 : linear_substitution_1 s.auxiliary_graph_polynomial (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim h_arg_10751 h_loc_5106
  have h_loc_13456 : linear_substitution_1 s.auxiliary_graph_polynomial M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact h_loc_5106 (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, complex_function_pairing, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := pow_mul_mem_of_le_1 (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [h_loc_24320]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [LeadingPolynomialData.equations] using he)
    have hrw : linear_substitution_1 s.auxiliary_graph_polynomial Δ ^ N * linear_substitution_1 s.auxiliary_graph_polynomial e ^ N =
        (linear_substitution_1 s.auxiliary_graph_polynomial (s.leading * s.denominator) ^ (k + 1) *
          (linear_substitution_1 s.auxiliary_graph_polynomial s.discriminant * linear_substitution_1 s.auxiliary_graph_polynomial M)) ^ N *
        (σ * linear_substitution_1 s.auxiliary_graph_polynomial e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact h_loc_7442 (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact h_arg_7922 h
        · exact h_loc_13456 h
    · exact h_loc_19612 h

end w_arith.AbelianHeights_1
