module
public import P.IndexedCoefficients_M50044

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private theorem sup_eq_of_attained {ι : Type} [Finite ι] {g : ι → ℝ} {M : ℝ} (hle : ∀ i, g i ≤ M)
    (i₀ : ι) (h : g i₀ = M) : ⨆ i, g i = M := by
  haveI : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← h]
  exact Finite.le_ciSup_of_le i₀ le_rfl

variable {K : Type} [Field K]

private theorem sup_powers_eq_max_pow (f : K → ℝ) (k : ℕ) (α : K) (h1 : f 1 = 1)
    (hp : ∀ j : ℕ, f (α ^ j) = f α ^ j) (h0 : 0 ≤ f α) :
    ⨆ i : Fin (k + 1 + 1), f ((Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) i) = max (f α) 1 ^ k := by
  have hM : 1 ≤ max (f α) 1 := le_max_right _ _
  have hle : ∀ i : Fin (k + 1 + 1), f ((Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) i) ≤ max (f α) 1 ^ k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact one_le_pow₀ hM
    | succ j =>
      rw [Fin.cons_succ]
      show f (α ^ (j : ℕ)) ≤ _
      rw [hp]
      calc f α ^ (j : ℕ) ≤ max (f α) 1 ^ (j : ℕ) := pow_le_pow_left₀ h0 (le_max_left _ _) _
        _ ≤ max (f α) 1 ^ k := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp j.isLt)
  rcases le_total (f α) 1 with hα | hα
  · refine sup_eq_of_attained hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα, one_pow]
  · refine sup_eq_of_attained hle (Fin.last k).succ ?_
    rw [Fin.cons_succ]
    show f (α ^ ((Fin.last k : Fin (k + 1)) : ℕ)) = _
    rw [Fin.val_last, hp, max_eq_left hα]

private theorem sup_pair_eq_max_1 (f : K → ℝ) (α : K) (h1 : f 1 = 1) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) = max (f α) 1 := by
  have hle : ∀ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) ≤ max (f α) 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact le_max_right _ _
    | succ j =>
      rw [Fin.cons_succ, Subsingleton.elim j 0]
      exact le_max_left _ _
  rcases le_total (f α) 1 with hα | hα
  · refine sup_eq_of_attained hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα]
  · refine sup_eq_of_attained hle (0 : Fin 1).succ ?_
    rw [Fin.cons_succ, max_eq_left hα]
    rfl

private theorem finite_mul_support_max_nonarch_one [NumberField K] (α : K) :
    (fun v : FinitePlace K => max (v α) 1).HasFiniteMulSupport := by
  rcases eq_or_ne α 0 with h0 | h0
  · simp only [h0, map_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem relative_height_powers [NumberField K] (k : ℕ) (α : K) :
    relativeLogHeight_1 (Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) = relativeLogHeight_1 (Fin.cons 1 ![α] : Fin (1 + 1) → K) ^ k := by
  have hI : ∀ w : InfinitePlace K,
      infiniteNorm_1 w (Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) = max (w α) 1 ^ k := fun w =>
    sup_powers_eq_max_pow w k α (map_one w) (map_pow w α) (apply_nonneg w α)
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm_1 w (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (w α) 1 := fun w =>
    sup_pair_eq_max_1 w α (map_one w)
  have hF : ∀ v : FinitePlace K,
      finite_place_vector_value v (Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) = max (v α) 1 ^ k := fun v =>
    sup_powers_eq_max_pow v k α (map_one v) (map_pow v α) (apply_nonneg v α)
  have dimension_eq : ∀ v : FinitePlace K, finite_place_vector_value v (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (v α) 1 := fun v =>
    sup_pair_eq_max_1 v α (map_one v)
  unfold relativeLogHeight_1
  simp only [hI, hI1, hF, dimension_eq]
  rw [mul_pow, finprod_pow (finite_mul_support_max_nonarch_one α), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  ring

theorem form_height_powers [NumberField K] (k : ℕ) (α : K) : formHeight_1 (power_vector k α) = k * formHeight_1 ![α] := by
  unfold formHeight_1 affineHeight_1
  rw [relative_height_powers, Real.log_pow]
  ring

theorem number_field_height_criterion_1 : number_field_polynomial_condition_219 := fun _ _ _ k α => (form_height_powers k α).le

end w_arith.Roth_1.Subspace_1
