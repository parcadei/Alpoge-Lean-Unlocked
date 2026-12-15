import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem is_unit_prime_mod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have eva_108 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 eva_108)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem measure_prime_condition_holds : core_extension := by
  intro logarithmic_bound_data h_loc_20273 h_arg_3926 map_product_le_add_degree_1 A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_arg_1469, -, -, -, h_arg_7301, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, h_arg_9680, -, -, -, -,
    h_arg_7936, -, h_arg_12273, -⟩ := logarithmic_bound_data.var
  obtain ⟨-, -, -, -, -, -, h_loc_21436, -⟩ := logarithmic_bound_data.eventually_transfer_to_alg_closed_fields
  have partial_derivative_relations := h_loc_20273 K dep τ hN hS
  have sl := h_arg_3926 K dep τ hN hS
  have hπ : 0 < K.π := hN.analytic_component_size.1
  have h_loc_16461 : CharZeroCoordinateData (R.Z ∘ Sum.inr) (hom_100 K dep ∘ Sum.inr) 0 :=
    h_arg_1469 R.Z (hom_100 K dep) 0 R.finite_index_condition_3 Function.Embedding.inr
  obtain ⟨B, hB, szp_100⟩ := (map_product_le_add_degree_1 K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (hom_100 K dep ∘ Sum.inr) 1 h_loc_16461
    (fun α => (partial_derivative_relations.size (.inr α)).2) partial_derivative_relations.card.2.2).1
  have h_loc_3077 : uniform_polynomial_criterion (fun β ω => cont_diff_at_complex_linear_apply (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (exists_valuation_adapted_coordinates K dep τ β) ω) (permute_configuration g R.F)
      (K.π / 4) :=
    h_arg_7936 _ _ _ (h_arg_7301 _ _ _ hoff fun β v => v (exists_valuation_adapted_coordinates K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h_loc_24806 => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_loc_3991 : P ≠ q := fun e => h_loc_24806 (e ▸ Finset.mem_insert_self q B)
  have h_loc_13053 : P ∉ B := fun h => h_loc_24806 (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, h_loc_16118⟩ := szp_100 P hP h_loc_13053
  obtain ⟨E, hE, hind⟩ := h_loc_21436 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.depends_on_right α) R.disjoint_span_image_1 h_loc_16118
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := is_unit_prime_mod_prime_pow h_loc_3991 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : FilteredNilpotentGenerators dep → (prime_place_data K dep → ℤ) → ℤ := fun β => (sl.exists_integer_function (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → prime_place_data K dep → ℤ := fun c x => R.Z (.inl x) (exists_countable_compatible_extension R.I c)
  let w : NormalizedWeightCoordinates dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1)
  let s : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → NormalizedWeightCoordinates dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → (NormalizedWeightCoordinates dep → ZMod ((P : ℕ) ^ n)) ≃ (NormalizedWeightCoordinates dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate hE.1 hind e
  let E₁ : NormalizedWeightCoordinates dep → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun α ω => e (PrimeLocalAnalysis.fin_110 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((cont_diff_at_complex_linear_apply (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (exists_valuation_adapted_coordinates K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.exists_integer_function (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (PrimeLocalAnalysis.fin_110 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => PrimeLocalAnalysis.FiniteMeasureModels.apply_extension_projection (R.left_depends_on_primes x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (PrimeLocalAnalysis.fin_110 R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (PrimeLocalAnalysis.fin_110 R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((cont_diff_at_complex_linear_apply (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (exists_valuation_adapted_coordinates K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (PrimeLocalAnalysis.fin_110 R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have h_loc_9427 : modular_observable_condition ((P : ℕ) ^ n) (fun β ω => cont_diff_at_complex_linear_apply (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (exists_valuation_adapted_coordinates K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_loc_11752 : modular_observable_condition ((P : ℕ) ^ n) (permute_configuration g R.F) E₁ (K.π + K.π / 4) := h_arg_5194 _ _ _ E₁ K.π (K.π / 4) h_loc_9427 h_loc_3077
  have hloc : ∀ β, Loc (permute_configuration g R.F β) := fun β => (R.finite_index_condition_3.1 (exists_valuation_adapted_coordinates K dep τ β)).prime_power_lift_condition_reindex g
  have h_loc_13482 := h_arg_9680 _ (permute_configuration g R.F) E₁ _ h_loc_11752 hloc g⁻¹
  have hlo_120 : permute_configuration g⁻¹ (permute_configuration g R.F) = R.F := by
    funext β
    show prime_power_lift_condition_reindex (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hlo_120] at h_loc_13482
  refine ⟨fun α => prime_power_lift_condition_reindex g⁻¹ (E₁ α), h_arg_12273 _ _ _ _ _ h_loc_13482 (by linarith), ?_⟩
  have hfix : (fun ω α => prime_power_lift_condition_reindex g⁻¹⁻¹ (prime_power_lift_condition_reindex g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show prime_power_lift_condition_reindex (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end w_arith.E.RationalUltrascale
