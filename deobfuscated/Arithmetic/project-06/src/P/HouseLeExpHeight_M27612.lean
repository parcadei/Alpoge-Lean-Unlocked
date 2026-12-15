import P.ModelLiftingPrinciples_M89658

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open NumberField Module w_arith.translated_modular_norm

variable {F : Type} [Field F] [NumberField F]

private theorem log_discriminant_nonneg_1 : 0 ≤ log_discriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_degree_sq_le_prime_constant : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ number_field_prime_constant F := by
  have := log_discriminant_nonneg_1 (F := F)
  unfold number_field_prime_constant
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem prime_constant_nonneg : 0 ≤ number_field_prime_constant F :=
  le_trans (by positivity) (log_degree_sq_le_prime_constant (F := F))

private theorem pow_clog_double_succ_le (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_option_finset_embedding {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem arithmetic_weight_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [lie_hom_of_commutator, h]

private theorem arithmetic_weight_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [lie_hom_of_commutator, h]

private theorem house_le_exp_height (x : 𝓞 F) : house (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
  rw [lie_hom_of_commutator, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem integral_basis_weight_bound {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : SmallIntegralBasis F ω)
    (j : Fin (finrank ℚ F)) : lie_hom_of_commutator (ω j) ≤ number_field_prime_constant F := by
  have hS : 1 ≤ independence_constant F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp log_discriminant_nonneg_1
  calc lie_hom_of_commutator (ω j) ≤ Real.log (independence_constant F * Real.exp (log_discriminant F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.norm_embedding_le_mul_height_of_ne_zero j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, independence_constant, Real.log_exp]
    _ ≤ number_field_prime_constant F := by
        unfold number_field_prime_constant
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem number_field_bound_holds : uniformity_condition_5 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have has_matrix_derivative_at_ratio : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_option_finset_embedding (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), pow_clog_double_succ_le _ has_matrix_derivative_at_ratio, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact arithmetic_weight_one.trans_le prime_constant_nonneg
      | some j => exact integral_basis_weight_bound hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, arithmetic_weight_zero]
      exact prime_constant_nonneg
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (number_field_prime_constant F + lie_hom_of_commutator x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : independence_constant F ≤ Real.exp (number_field_prime_constant F) :=
            Real.exp_le_exp.2 log_degree_sq_le_prime_constant
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ independence_constant F * house (x : F) := hω.abs_repr_le_mul_house x j
            _ ≤ Real.exp (number_field_prime_constant F) * Real.exp (lie_hom_of_commutator x) :=
              mul_le_mul hS (house_le_exp_height x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (number_field_prime_constant F + lie_hom_of_commutator x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
