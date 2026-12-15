module
public import P.PrimeUltrascaleBounds_M93821

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def variable_change_equiv : endpoint_order_condition Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

def pair_coordinate (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem pair_coordinate_injective (π : Pl) : Function.Injective (pair_coordinate e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def finite_ball_profile_1 (g : FiniteSetWithZeroAndFinset) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := com_125.bal_100 m (⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i)

theorem ultrascale_bounds_pair_reindex [Fintype σ] {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H) (π : Pl) :
    PrimeUltrascaleBounds c sc g variable_change_equiv (fun i => st (pair_coordinate e π i)) m l L q₀ (fun i => N (pair_coordinate e π i))
      (fun i => Q (pair_coordinate e π i)) H where
  prime := h.prime
  prime_le_scale := h.prime_le_scale
  weight_sequence_bounds := h.weight_sequence_bounds
  exp_ceil_log_le := h.exp_ceil_log_le
  depth := h.depth
  concatenate_intervals := fun _ => h.concatenate_intervals _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  energy_gap_le_perturbed_norm_sq := fun _ m μ => h.energy_gap_le_perturbed_norm_sq π m μ
  eight_le_level := fun _ => h.eight_le_level _
  hundred_le_Q := fun _ => h.hundred_le_Q _
  pointwise_pos := fun _ => h.pointwise_pos _
  mul_weight_bound := fun _ => h.mul_weight_bound π
  measure_family := fun _ => h.measure_family _
  one_le_height_3 := h.one_le_height_3
  finite_measure_eq := h.finite_measure_eq
  card_le := by
    have hc := Fintype.card_le_of_injective _ (pair_coordinate_injective e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12
