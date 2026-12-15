module
public import P.NumberFieldEstimate_M11679

@[expose] public section

namespace IntegralModel

open AbcStatement_1 Corollaries_1 Polynomial

private theorem log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private theorem logarithmic_radical_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ logarithmicRadical_1 x := by
  unfold logarithmicRadical_1
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

theorem etale_solution_mono_1 {d : ℕ} {ε ε' A A' : ℝ} (h : EtaleSolution d ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    EtaleSolution d ε' A' := by
  intro F _ _ hd x hx0 hx1
  have h1 := h F hd x hx0 hx1
  have hn := logarithmic_radical_nonneg x
  have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
    linarith [log_abs_number_field_discr_nonneg_1 F]
  have h2 : (1 + ε) * logarithmicRadical_1 x ≤ (1 + ε') * logarithmicRadical_1 x :=
    mul_le_mul_of_nonneg_right (by linarith) hn
  have h3 : A * (1 + Real.log |(NumberField.discr F : ℝ)|) ≤
      A' * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right hA hD
  linarith

theorem exists_etale_solution_family {ε : ℝ} (h : epsilon_bound_condition ε) : ∃ a : ℕ → ℕ, ∀ d, EtaleSolution d ε (a d) := by
  choose A hA using h
  exact ⟨fun d => ⌈A d⌉₊, fun d => etale_solution_mono_1 (hA d) le_rfl (Nat.le_ceil _)⟩

theorem exists_number_field_estimate (h : Uniform_1) : ∃ A : ℕ → ℕ → ℕ, number_field_estimate A := by
  have hU : ∀ n : ℕ, epsilon_bound_condition (1 / ((n : ℝ) + 1)) := fun n => h _ (by positivity)
  choose A hA using fun d n => hU n d
  exact ⟨fun d n => ⌈A d n⌉₊, fun d n => etale_solution_mono_1 (hA d n) le_rfl (Nat.le_ceil _)⟩

theorem dedekind_hypothesis_of_prime_bound {s : ℕ → ℕ → ℕ} (h : prime_polynomial_degree_condition s) :
    schinzel_tijdeman_bound := by
  intro f hf
  refine ⟨s f.natDegree (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs),
    fun x y m hy hfx => h _ _ f le_rfl (fun i => ?_) hf x y m hy hfx⟩
  rw [Int.abs_eq_natAbs]
  by_cases hi : i ≤ f.natDegree
  · have := Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact_mod_cast this
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity

theorem exists_computable_number_field_estimate (h : rational_abc_inequality_4) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ number_field_estimate A := by
  obtain ⟨A, hA, h_loc_14065⟩ := h
  exact ⟨A, hA, fun d n => by simpa using h_loc_14065 d n⟩

end IntegralModel
