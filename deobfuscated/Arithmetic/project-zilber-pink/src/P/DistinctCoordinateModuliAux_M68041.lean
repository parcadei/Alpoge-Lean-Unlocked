module
public import P.FiniteSystemHypotheses_M70976
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.PlaceIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def coordinate_extension {w : FlatUltrafilterModel L} {Alg_100 : ν → ℕ} (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (x y : ν) :
    ∀ i : FiniteSystemHypotheses x y ⊕ Unit, characteristic_locus → mem_of_coordinate_extension w.D (lattice_pair_height_data Alg_100 x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def split_two_coordinates_equiv (w : FlatUltrafilterModel L) (Alg_100 : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) ≃ mem_of_coordinate_extension w.D (Alg_100 x) × ultrafilter_pair_space w Alg_100 x y × mem_of_coordinate_extension w.D (Alg_100 y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, finite_index_system_data⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def pair_coordinate_map_1 (w : FlatUltrafilterModel L) (Alg_100 : ν → ℕ) (x y : ν) :
    ultrafilter_pair_space w Alg_100 x y × mem_of_coordinate_extension w.D (Alg_100 y) ≃ ∀ i : FiniteSystemHypotheses x y ⊕ Unit, mem_of_coordinate_extension w.D (lattice_pair_height_data Alg_100 x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : FlatUltrafilterModel L} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]

theorem distinct_coordinate_moduli_aux {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    siegel_uniformization_1 fun o => (X x o, (fun γ : FiniteSystemHypotheses x y => X γ.1 o), X y o) :=
  siegel_uniformization_comp_equiv hX (split_two_coordinates_equiv w Alg_100 x y hxy)

theorem uniform_pair_of_distinct {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    siegel_uniformization_1 fun o i => coordinate_extension X x y i o := by
  have h₁ : siegel_uniformization_1 fun o => ((fun γ : FiniteSystemHypotheses x y => X γ.1 o), X y o) :=
    uniformization_right (E := X x) (E' := fun o => ((fun γ : FiniteSystemHypotheses x y => X γ.1 o), X y o)) (distinct_coordinate_moduli_aux hX hxy)
  have h₂ := siegel_uniformization_comp_equiv h₁ (pair_coordinate_map_1 w Alg_100 x y)
  have e : (fun o i => coordinate_extension X x y i o) = fun o => pair_coordinate_map_1 w Alg_100 x y ((fun γ : FiniteSystemHypotheses x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem uniformization_eval {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, characteristic_locus → Γ i} (h : siegel_uniformization_1 fun o i => E i o) (i : ι) : siegel_uniformization_1 (E i) :=
  siegel_uniformization_fst_of_prod_1 (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (siegel_uniformization_comp_equiv h (Equiv.piSplitAt i Γ))

theorem card_coordinate_extension_le_exp {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (mem_of_coordinate_extension w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem mul_quartic_add_two_le_pow {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have abv_100 : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c₂ cF : ℕ} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem ultrascale_basic_bounds (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) :
    1 ≤ g.β ∧ 100 ≤ measure_eq_2 ∧ measure_eq_2 ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ measure_eq_2 ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.log_terms_le_fractional_powers.1.2.2.2.1
  have h_loc_3358 := K.hundred_le_parameter
  have h_loc_10516 : measure_eq_2 ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (place_index p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ measure_eq_2 := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (place_index p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.sum_compl_coordinates_pow_nonneg]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.exists_computable_growth_exponent P hP).2
  exact ⟨hβ, h_loc_3358, h_loc_10516, hd, hY⟩

theorem scale_bounds_of_finite_scale (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.finite_scale_condition N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, h_loc_10516, -, hY⟩ := ultrascale_basic_bounds K
  obtain ⟨-, hn, hY', hT', -⟩ := K.scale_parameters_eq
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.hundred_le_thirtieth_power]
  refine ⟨le_trans ?_ hs, hl.trans h_loc_10516⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem exists_coordinate_family (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.galois_profile_condition Alg_100 a) (hν : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 + 2)
    {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 x) (τ : L ≃ₐ[ℚ] L) {fin_100 : ℝ} (h_measurable_7 : g.β ≤ fin_100) (h_loc_14421 : fin_100 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (weight_difference_bound : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y),
      pair_scale_construction x y hxy X a τ fin_100 integer_index_set := by
  obtain ⟨hβ, h_loc_3358, h_loc_10516, hd, hY⟩ := ultrascale_basic_bounds K
  have hT := sc.hundred_le_thirtieth_power
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_loc_6260 : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (FiniteSystemHypotheses x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (split_two_indices x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ measure_eq_2 * (measure_eq_2 ^ 4 + 2) :=
          mul_le_mul hd h_loc_6260 (Nat.cast_nonneg _) (by linarith)
      _ ≤ measure_eq_2 ^ 30 := mul_quartic_add_two_le_pow h_loc_3358
  have h_mem_588 : (Fintype.card (FiniteSystemHypotheses x y) : ℝ) ≤ measure_eq_2 ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans h_loc_6260
  have h_le_7842 : (Fintype.card (ultrafilter_pair_space w Alg_100 x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : FiniteSystemHypotheses x y, (Fintype.card (mem_of_coordinate_extension w.D (Alg_100 γ.1)) : ℝ)) ≤ ∏ h_arg_7046 : FiniteSystemHypotheses x y, Real.exp measure_eq_2 :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => card_coordinate_extension_le_exp (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (FiniteSystemHypotheses x y) * measure_eq_2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (FiniteSystemHypotheses x y) : ℝ) * measure_eq_2 ≤ (measure_eq_2 ^ 4 + 2) * measure_eq_2 :=
                mul_le_mul_of_nonneg_right h_mem_588 (by linarith)
            _ = measure_eq_2 * (measure_eq_2 ^ 4 + 2) := by ring
            _ ≤ measure_eq_2 ^ 30 := mul_quartic_add_two_le_pow h_loc_3358
  have h_le_5321 : (Fintype.card (mem_of_coordinate_extension w.D (Alg_100 y)) : ℝ) ≤ Real.exp sc.T :=
    (card_coordinate_extension_le_exp (hK.2 y).2.2).trans (Real.exp_le_exp.mpr h_loc_10516)
  have h_loc_19637 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ lattice_pair_height_data Alg_100 x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (lattice_pair_height_data Alg_100 x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact scale_bounds_of_finite_scale K hc (hK.2 γ.1)
    · exact scale_bounds_of_finite_scale K hc (hK.2 y)
  have hU := uniform_pair_of_distinct hX hxy
  have local_galois_condition : ∀ P ∈ sc.ω.S, ∃ E : (FiniteSystemHypotheses x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (coordinate_extension X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.GermExpressionBound := K.log_terms_le_fractional_powers.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with h_arg_4920
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with h_arg_5284
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have h_lt_1269 : (0 : ℝ) < M := by nlinarith
    have h_lt_375 : 0 < M := by exact_mod_cast h_lt_1269
    have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h_mem_1963 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate hPs sc.n (q := lattice_pair_height_data Alg_100 x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ h_lt_375)
      (fun i => by
        have h₁ := (h_loc_19637 i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) h_lt_1269.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (coordinate_extension X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.log_terms_le_fractional_powers.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_mem_1963.ne',
      div_le_div_iff₀ h_lt_1269 (by norm_num)]
    have h_ne_zero_1056 : 0 < g.β := by linarith
    have hlo_102 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [h_arg_4920]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := hlo_102
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr h_ne_zero_1056])
  let integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (split_two_indices x y hxy i.1, i.2)
      concatenate_intervals := fun _ => (hK.1 _).1
      scaled_pair_bound := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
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
      uniform_comparison := fun i => uniformization_eval hU i
      initial_bound_eq := fun γ _ _ h => congrFun h γ
      random_variable_refl := fun _ _ _ h => h
      uniform_power_bounds := h_loc_19637
      local_galois_condition := local_galois_condition
      index_bounds := ⟨hQ, (scale_bounds_of_finite_scale K hc (hK.2 x)).2⟩ }
  refine ⟨integer_index_set, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.PlaceIntegration_1
