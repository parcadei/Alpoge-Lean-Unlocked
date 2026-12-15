module

public import P.Eval2PderivSumSmulMap_M00513
public import P.MeasureLiftAddErrorLe_M30674

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {Φ : Type} {r : ℕ}

theorem abs_scalar_step_matrix_le {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |scalar_step_matrix r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases intermediate_valuation_condition_holds_2 : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm intermediate_valuation_condition_holds_2] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp intermediate_valuation_condition_holds_2)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [scalar_step_matrix]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem abs_fiber_transform_le {r : ℕ} (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(fiber_transform v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [fiber_transform, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [fiber_transform, exists_unique_power_series_lift, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((scalar_step_matrix r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((scalar_step_matrix r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((scalar_step_matrix r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast abs_scalar_step_matrix_le (wed_100 u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem fiber_weight_transform_add (v : marked_geometric_fiber) (x y : Φ × Fin (r + 1) → ℤ) :
    fiber_weight_transform v (x + y) = fiber_weight_transform v x + fiber_weight_transform v y := by
  funext p
  cases v <;> simp [fiber_weight_transform, fiber_transform, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem event_mass_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem event_mass_exists_le_sum {ι : Type} [Fintype ι] (E : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i, E i ω) ≤ ∑ i, thi_100 (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold thi_100
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem event_mass_or_le (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem wraparound_probability_bound {N : ℕ} [NeZero N] {X : characteristic_locus → ZMod N} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    thi_100 (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  Ari_102.PrimeLocalAnalysis.ResidueSums.measure_lift_add_error_le hX hi hb

end ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5
