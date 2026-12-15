import P.ExtensionDegreeBoundOfFunctions_M41202
import P.ExistsAlgebraicallyClosedLift_M01412

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
open NumberField Module CountingFields_1

namespace number_field_prime_condition_65

theorem card_fin_endomorphisms (n : ℕ) : Fintype.card (Fin (n + 1) → Fin (n + 1)) = (n + 1) ^ (n + 1) := by
  simp

theorem cast_mul_pred_add_one (N g : ℕ) (hN : 0 < N) : ((N * (g + 1) - 1 : ℕ) : ℝ) + 1 = N * (g + 1) := by
  have h : N * (g + 1) - 1 + 1 = N * (g + 1) := Nat.sub_add_cancel (Nat.mul_pos hN (Nat.succ_pos g))
  rw [← Nat.cast_add_one, h]
  push_cast
  ring

theorem exp_nat_le_three_pow (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k

theorem tagged_matrix_transfer (N g k : ℕ) (M J : ℝ) (hN : 0 < N) (hM : 1 ≤ M) (blo_104 : 0 ≤ J)
    (h_le_4501 : J ≤ k + 1 + Real.log M) :
    (Real.exp (J / (N * (g + 1))) + 1) ^ N ≤ 2 ^ N * 3 ^ (k + 1) * M ^ (1 / (g + 1 : ℝ)) := by
  have log_size_le : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : (1 : ℝ) ≤ g + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hx : 1 ≤ Real.exp (J / (N * (g + 1))) := Real.one_le_exp (div_nonneg blo_104 (by positivity))
  have h1 : (Real.exp (J / (N * (g + 1))) + 1) ^ N ≤ (2 * Real.exp (J / (N * (g + 1)))) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  have h2 : (2 * Real.exp (J / (N * (g + 1)))) ^ N = 2 ^ N * Real.exp (J / (g + 1)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    field_simp
  have h3 : Real.exp (J / (g + 1)) ≤ Real.exp (k + 1) * M ^ (1 / (g + 1 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : ((k : ℝ) + 1) / (g + 1) ≤ k + 1 := div_le_self (by positivity) hg
    have hs : J / (g + 1) ≤ (k + 1 + Real.log M) / (g + 1) :=
        div_le_div_of_nonneg_right h_le_4501 (by positivity)
    have he : (k + 1 + Real.log M) / (g + 1) =
        ((k : ℝ) + 1) / (g + 1) + Real.log M * (1 / (g + 1)) := by
      field_simp
    linarith
  have h4 : Real.exp (k + 1) ≤ 3 ^ (k + 1) := by
    have := exp_nat_le_three_pow (k + 1)
    push_cast at this
    exact this
  have h5 : (0 : ℝ) ≤ M ^ (1 / (g + 1 : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc (Real.exp (J / (N * (g + 1))) + 1) ^ N ≤ 2 ^ N * Real.exp (J / (g + 1)) := h2 ▸ h1
    _ ≤ 2 ^ N * (Real.exp (k + 1) * M ^ (1 / (g + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 2 ^ N * (3 ^ (k + 1) * M ^ (1 / (g + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h5) (by positivity)
    _ = 2 ^ N * 3 ^ (k + 1) * M ^ (1 / (g + 1 : ℝ)) := by ring

theorem cast_field_count_bound (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (n g : ℕ) :
    (extension_degree_bound_of_functions c J₀ (n + 1) g : ℝ) = 2 ^ ((n + 1) ^ (n + 1)) *
      3 ^ (J₀ n (c n) ((n + 1) ^ (n + 1) * (g + 1) - 1) + 1) := by
  simp only [extension_degree_bound_of_functions, Nat.add_sub_cancel]
  push_cast
  ring

end number_field_prime_condition_65

open number_field_prime_condition_65 in
theorem intermediate_field_estimate_4 : intermediate_field_condition_106 := by
  intro c J₀ discriminant generated count d g m M hm hmM
  classical
  cases d with
  | zero =>
    have hS : {K : Subfields_1 | finrank ℚ K.1 = 0 ∧ (discr K.1).natAbs ≤ M ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd h (Module.finrank_pos).ne'
    rw [hS]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    positivity
  | succ n =>
    set N : ℕ := Fintype.card (Fin (n + 1) → Fin (n + 1)) with hN
    have h_loc_18919 : N = (n + 1) ^ (n + 1) := card_fin_endomorphisms n
    have h_le_1119 : 0 < N := Fintype.card_pos
    set e : ℕ := N * (g + 1) - 1
    have he1 : (e : ℝ) + 1 = N * (g + 1) := cast_mul_pred_add_one N g h_le_1119
    set k : ℕ := J₀ n (c n) e
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hm hmM)
    have first_period_eq : (0 : ℝ) < M := by linarith
    have h_le_2254 : 0 ≤ Real.log M := Real.log_nonneg hM1
    set J : ℝ := max (k : ℝ) (1 + Real.log M)
    have h_le_4501 : (k : ℝ) ≤ J := le_max_left _ _
    have h_le_1544 : 1 + Real.log M ≤ J := le_max_right _ _
    have h_loc_10918 : (m : ℝ) ≤ Real.exp J := by
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have h2 : Real.exp (Real.log M) = M := Real.exp_log first_period_eq
      have h3 : Real.exp (Real.log M) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
      linarith
    set P : Subfields_1 → Prop := fun K => finrank ℚ K.1 = n + 1 ∧ (discr K.1).natAbs ≤ M ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m
    have hgen : ∀ K : Subfields_1, P K → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K.1,
        IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
          ∃ z, NumberFieldIdeals_1.IntegralConjugateFamily m π z ∧ ‖z‖ ≤ Real.exp ((c n : ℕ) * J) ∧ z 0 =
              NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K (α π) := by
      intro K hK
      obtain ⟨hd, hD, hp⟩ := hK
      obtain ⟨α, hα, stable_subspace_of_commuting_span⟩ := generated n K.1 (NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K) m hd
          (fun x => discriminant K.1 (NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K) m x hp)
      refine ⟨α, hα, fun π => ?_⟩
      rcases stable_subspace_of_commuting_span π with h0 | ⟨z, hz, hme_111, h_loc_8439⟩
      · exact Or.inl h0
      · refine Or.inr ⟨z, hz, le_trans hme_111 (Real.exp_le_exp.mpr ?_), h_loc_8439⟩
        have hD1 := NumberFieldIdeals_1.indexed_field_extension_principle.one_le_abs_discr_1 K.1
        have h_loc_17611 : |(discr K.1 : ℝ)| ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hD
        have exh_100 : Real.log |(discr K.1 : ℝ)| ≤ Real.log M := Real.log_le_log (by linarith) h_loc_17611
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    choose α h_loc_15816 h_arg_200 using hgen
    let tuple : Subfields_1 → (Fin (n + 1) → Fin (n + 1)) → ℂ := fun K π =>
      if h : P K then NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K (α K h π) else 0
    have hinj : Set.InjOn tuple {K | P K} := by
      intro K₁ h₁ K₂ h₂ hg
      have h₁' : P K₁ := h₁
      have h₂' : P K₂ := h₂
      have com_102 : (fun π => (α K₁ h₁' π : AlgebraicClosure ℚ)) = fun π =>
          (α K₂ h₂' π : AlgebraicClosure ℚ) := by
        funext π
        have := congrFun hg π
        have e₁ : tuple K₁ π = NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K₁ (α K₁ h₁' π) := dite_eq_left h₁'
        have e₂ : tuple K₂ π = NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K₂ (α K₂ h₂' π) := dite_eq_left h₂'
        rw [e₁, e₂] at this
        exact NumberFieldIdeals_1.indexed_field_extension_principle.algebraic_closure_embedding.toRingHom.injective this
      apply Subtype.ext
      rw [NumberFieldIdeals_1.indexed_field_extension_principle.field_eq_adjoin_generators K₁ _ (h_loc_15816 K₁ h₁'), NumberFieldIdeals_1.indexed_field_extension_principle.field_eq_adjoin_generators K₂
          _ (h_loc_15816 K₂ h₂'), com_102]
    have hbound : ∀ t : Finset Subfields_1, ↑t ⊆ {K | P K} →
        (t.card : ℝ) ≤ (Real.exp (J / (e + 1)) + 1) ^ N := by
      intro t ht
      let T : (Fin (n + 1) → Fin (n + 1)) → Finset ℂ :=
          fun π => (t.image fun K => tuple K π).erase 0
      have hT : ∀ π, ((T π).card : ℝ) ≤ Real.exp (J / (e + 1)) := by
        intro π
        refine count n (c n) e π J h_le_4501 m (T π) hm h_loc_10918 fun y hy => ?_
        simp only [T, Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨hy0, K, hK, rfl⟩ := hy
        have hPK : P K := ht hK
        simp only [tuple, dite_eq_left hPK] at hy0 ⊢
        rcases h_arg_200 K hPK π with h0 | ⟨z, hz, hme_111, h_loc_8439⟩
        · exact absurd (by rw [h0, map_zero] :
                             NumberFieldIdeals_1.indexed_field_extension_principle.exists_algebraically_closed_lift K (α K hPK π) = 0) hy0
        · exact ⟨z, hz, hme_111, h_loc_8439⟩
      have hsub : t.image tuple ⊆ Fintype.piFinset fun π => insert 0 (T π) := by
        intro y hy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hy
        rw [Fintype.mem_piFinset]
        intro π
        by_cases h0 : tuple K π = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hK⟩)
      have hcard : t.card = (t.image tuple).card :=
        (Finset.card_image_of_injOn (fun K₁ h₁ K₂ h₂ => hinj (ht h₁) (ht h₂))).symm
      have h1 : ((t.image tuple).card : ℝ) ≤ ∏ π, ((insert 0 (T π)).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Fintype.card_piFinset] at this
        exact_mod_cast this
      have h2 : ∏ π, ((insert 0 (T π)).card : ℝ) ≤
          ∏ h_arg_6281 : Fin (n + 1) → Fin (n + 1), (Real.exp (J / (e + 1)) + 1) := by
        refine Finset.prod_le_prod₀ (fun π _ => Nat.cast_nonneg _) fun π _ => ?_
        have := Finset.card_insert_le (0 : ℂ) (T π)
        have h3 : ((insert 0 (T π)).card : ℝ) ≤ (T π).card + 1 := by exact_mod_cast this
        linarith [hT π]
      rw [Finset.prod_const, Finset.card_univ, ← hN] at h2
      rw [hcard]
      linarith
    apply NumberFieldIdeals_1.indexed_field_extension_principle.at_most_of_finset_card_le
    intro t ht
    refine le_trans (hbound t ht) ?_
    have h_loc_16021 : 0 ≤ J := by linarith
    have h_le_7274 : J ≤ k + 1 + Real.log M := max_le (by linarith) (by linarith)
    rw [he1, cast_field_count_bound, ← h_loc_18919]
    exact tagged_matrix_transfer N g k M J h_le_1119 hM1 h_loc_16021 h_le_7274

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition

end

end
