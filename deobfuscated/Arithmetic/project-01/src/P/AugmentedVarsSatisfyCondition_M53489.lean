module

public import P.ValuativeRankOneBounds_M72248

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

namespace LeadingPolynomialData

variable {n : ℕ} (s : LeadingPolynomialData n)

private theorem linear_substitution_rename_cast_succ (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    linear_substitution_1 lam (rename Fin.castSucc f) = f := by
  unfold linear_substitution_1
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem augmented_vars_satisfy_condition (h_arg_9591 : ∀ v ∈ s.leading.vars, s.admissible_variable v)
    (h_arg_11300 : ∀ v ∈ s.remainder.vars, s.coordinate_integrality_condition v) :
    ∀ v ∈ s.augmented_integer_poly.vars, s.coordinate_integrality_condition v := by
  classical
  intro v wed_100
  have hv' := vars_add_subset _ _ wed_100
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (h_arg_9591 v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact h_arg_11300 v h1

end LeadingPolynomialData

theorem intermediate_field_reduction_5 : field_stability_of_degree_and_coeff_bounds := by
  classical
  intro h_loc_3778 h_loc_22298 n P s hs f hf
  obtain ⟨⟨-, h_arg_9591, h_arg_11300, h_arg_11411, h_arg_6343, h_arg_67, -, -⟩, hG, hO, -, -, -, stable_subspace_of_commuting_span⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (linear_substitution_1 s.auxiliary_graph_polynomial)
  have hlo_136 : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have h_ne_zero_517 : f' ∈ J := by
    change linear_substitution_1 s.auxiliary_graph_polynomial f' ∈ P
    rw [hf', LeadingPolynomialData.linear_substitution_rename_cast_succ]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.exists_cleared_numerator
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v wed_100 h_le_8802
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp h_le_8802
    exact (h_arg_6343 _ wed_100).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v wed_100 h_le_8802
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp h_le_8802
    simp only [h, Fin.lastCases_castSucc] at wed_100
    exact h_arg_67 x₀ hx₀ _ wed_100 y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, h_arg_7444, -, -, hq₁⟩ := h_loc_3778 (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.successor_variable x₀ := by
      simp [h, LeadingPolynomialData.successor_variable]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.augmented_integer_poly.totalDegree
  obtain ⟨Q, r, height_ratio_le, h_arg_14367, -, -, -, h_loc_11005⟩ := h_loc_22298 (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u h_arg_11411 (fun v wed_100 => (h_arg_9591 v wed_100).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have h_loc_7129 : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.augmented_integer_poly := rfl
  rw [h_loc_7129] at height_ratio_le h_loc_11005
  have h_loc_24264 : s.augmented_integer_poly ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h_mem_1568 : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ h_ne_zero_517) (hlo_136 hsum)
  have h_mem_1104 : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.augmented_integer_poly := by
      rw [height_ratio_le]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ h_mem_1568) (J.mul_mem_left _ (hlo_136 h_loc_24264))
  have hr0 : r = 0 := by
    refine stable_subspace_of_commuting_span r ?_ h_arg_14367 h_mem_1104
    intro v wed_100
    rcases h_loc_11005 v wed_100 with h1 | h1
    · intro x hx hvx
      exact h_arg_7444 v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.augmented_vars_satisfy_condition h_arg_9591 h_arg_11300 v h1
  rw [hr0, add_zero] at height_ratio_le
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have h_loc_3471 : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.augmented_integer_poly +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← height_ratio_le, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h_loc_24264) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ h_loc_3471

end w_arith.AbelianHeights_1
