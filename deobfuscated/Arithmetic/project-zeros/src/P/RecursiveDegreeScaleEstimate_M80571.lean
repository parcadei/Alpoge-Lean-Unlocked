module

public import P.SmallRangeSequence_M22798
public import P.PeriodUniformization_M74610
public import P.DistinctCoordinateModuliAux_M68041
public import P.BoundOfGaloisAction_M48304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
open com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.PlaceIntegration_1 Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_extension_estimate_2 {w : Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} (h_loc_2028 : w.ball_scale_condition c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, characteristic_locus → mem_of_coordinate_extension w.D (q z)}
    (hX : siegel_uniformization_1 fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (log_height_le_of_size_bound : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (FiniteSystemHypotheses x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (coordinate_extension X x y γ)) := by
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_2028.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.exists_computable_growth_exponent P hP).2
  have h_loc_19637 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ lattice_pair_height_data q x y i := by
    rintro (γ | ⟨⟩)
    · exact log_height_le_of_size_bound γ.1
    · exact log_height_le_of_size_bound y
  have hU := uniform_pair_of_distinct hX hxy
  intro P hP
  have hPs : P ∈ w.GermExpressionBound := h_loc_2028.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with h_arg_4920
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with h_arg_5284
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have h_lt_1269 : (0 : ℝ) < M := by nlinarith
  have h_lt_375 : 0 < M := by exact_mod_cast h_lt_1269
  have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1963 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate hPs sc.n (q := lattice_pair_height_data q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ h_lt_375)
    (fun i => by
      have h₁ := h_loc_19637 i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) h_lt_1269.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (coordinate_extension X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := h_loc_2028.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_mem_1963.ne',
    div_le_div_iff₀ h_lt_1269 (by norm_num)]
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (EquivariantRadialContraction.bound_of_galois_action w.radial_contraction 1).card_le
    have nonvanishing_on_closed_ball_of_frequently : w.extension_set_of_finset ≤ sc.T := by
      have hlo_156 := h_loc_2028.2.2.2
      have hc1 := (EquivariantRadialContraction.bound_of_galois_action w.radial_contraction 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have hlo_102 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [h_arg_4920]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := hlo_102
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr h_ne_zero_1056])

def galois_pair_weight_condition (w : Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → galois_weight_type L)
    (τ : L ≃ₐ[ℚ] L) (fin_100 : ℝ) (h_loc_2028 : w.ball_scale_condition c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (h_mem_1067 : ∀ z, galois_weight_type.power_series_evaluation_condition g sc.n (a z))
    (h_measurable_7 : g.β ≤ fin_100) (h_loc_14421 : fin_100 ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (weight_difference_bound : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ fin_100 * ((a x τ k μ : ℝ) - a y τ k μ) ∧ fin_100 * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : siegel_uniformization_1 fun o z => X z o)
    (h_le_7842 : (Fintype.card (ultrafilter_pair_space w q x y) : ℝ) ≤ Real.exp sc.T)
    (h_le_5321 : (Fintype.card (mem_of_coordinate_extension w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (log_height_le_of_size_bound : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w q x y) (mem_of_coordinate_extension w.D (q y)) (q x) (lattice_pair_height_data q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (split_two_indices x y hxy)]; exact hcard
  a := fun i => a (split_two_indices x y hxy i.1) i.2
  concatenate_intervals := fun i => (h_mem_1067 _ i.2).1
  scaled_pair_bound := fun i => (h_mem_1067 _ i.2).2.1
  le_one := fun i => (h_mem_1067 _ i.2).2.2
  fin_100 := fin_100
  beta_le_mul := h_measurable_7
  le_scaled_bound := h_loc_14421
  int := hint
  field_tower_derivation_property_of_uniformity := weight_difference_bound
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  mem_family := h_le_7842
  local_condition_1 := h_le_5321
  eventually_norm_sub_fderiv_le_second_variable := distinct_coordinate_moduli_aux hX hxy
  U := coordinate_extension X x y
  uniform_comparison := fun i => uniformization_eval (uniform_pair_of_distinct hX hxy) i
  initial_bound_eq := fun γ _ _ h => congrFun h γ
  random_variable_refl := fun _ _ _ h => h
  uniform_power_bounds := by
    rintro (γ | ⟨⟩)
    · exact log_height_le_of_size_bound γ.1
    · exact log_height_le_of_size_bound y
  local_galois_condition := coordinate_extension_estimate_2 h_loc_2028 hc₂ hX hxy fun z => (log_height_le_of_size_bound z).1
  index_bounds := ⟨hN, (log_height_le_of_size_bound x).2⟩

theorem recursive_degree_scale_estimate {d extension_set_of_finset T β τ Q Υ recursive_degree_bound_1 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (has_matrix_derivative_at_ratio : 0 ≤ d) (extension_size_le : extension_set_of_finset ≤ T) (h_ne_85 : 1 ≤ extension_set_of_finset) (hQ : 1 ≤ Q) (h_le_952 : recursive_degree_bound_1 ≤ extension_set_of_finset ^ 3 * T ^ 62 * Q + 1)
    (h_le_468 : (β * T) ^ 80 ≤ Υ ^ 2) : d * recursive_degree_bound_1 / (Q * Υ ^ 2) ≤ τ / 4 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_lt_1302 : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) h_le_468
  rw [div_le_iff₀ (by positivity)]
  have hc3 : extension_set_of_finset ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) extension_size_le 3
  have h_loc_2044 : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) pol_110]
  have hB1 : extension_set_of_finset ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : extension_set_of_finset ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * recursive_degree_bound_1 ≤ 2 * T ^ 66 * Q := by
    calc d * recursive_degree_bound_1 ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (h_le_952.trans hB1) has_matrix_derivative_at_ratio
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have h_le_3817 : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by norm_num)))
  have h_le_2408 : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have h_le_239 : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul h_le_2408 (mul_le_mul_of_nonneg_right h_le_3817 h_le_239) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * recursive_degree_bound_1 ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h_le_468 (by linarith)) (by positivity) (by
          have := inv_pos.mpr h_ne_zero_1056; linarith)

theorem split_indices_swap {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → galois_weight_type L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (FiniteSystemHypotheses x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (split_two_indices x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if split_two_indices x y hxy p.1 = x then a y else if split_two_indices x y hxy p.1 = y then a x else a (split_two_indices x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : split_two_indices x y hxy none = x := rfl
  have ny : split_two_indices x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : split_two_indices x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end ExtendedRiemannHypothesis_1.GaloisMeasure_9

end
