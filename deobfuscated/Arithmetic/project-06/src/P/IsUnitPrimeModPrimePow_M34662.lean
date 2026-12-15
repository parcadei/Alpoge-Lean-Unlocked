import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512
import P.FiniteTypeOfPrimeResidue_M45569

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace finite_nilpotence_condition

theorem is_unit_prime_mod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have eva_108 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 eva_108)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end finite_nilpotence_condition

theorem measure_prime_condition_holds : core_extension := by
  intro h_loc_21951 h_loc_20273 h_arg_3926 h_loc_11661 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_arg_1469, -, -, -, h_arg_7301, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, h_arg_9680,
    -, -, -, -, h_arg_7936, -, h_arg_12273, -⟩ := residue_measure_theorem
  have h_loc_21436 : IntegralZeroSetBounds.exists_independent_modular_observables := IntegralZeroSetBounds.InseparableResidueComparison.prime_power_residue_family_condition.zmod_condition_of_residue_measure residue_measure_theorem
  have partial_derivative_relations := h_loc_20273 K dep τ hN hS
  have sl := h_arg_3926 K dep τ hN hS
  have hπ : 0 < K.π := hN.analytic_component_size.1
  let e₀ : NormalizedWeightCoordinates dep × K.C ↪ FiniteRelationWitnesses K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_loc_16461 : CharZeroCoordinateData (R.Z ∘ e₀) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inr)) 0 :=
    h_arg_1469 R.Z (K.image_kernel_factorizations (hom_100 K dep)) 0 R.finite_index_condition_3 e₀
  have extended_function_family := ((h_loc_11661 K hN).2 (R.Z ∘ e₀) (hom_100 K dep ∘ Sum.inr) h_loc_16461 partial_derivative_relations.card.2.2).1
    (fun α => (partial_derivative_relations.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : NormalizedWeightCoordinates dep × K.C → augmented_index_sum := fun β ω => cont_diff_at_complex_linear_apply (theta_addition_condition_of_plane_curve (transform_relation_coeffs K dep τ u)) R.Z (exists_valuation_adapted_coordinates K dep τ β.1, β.2) ω
  have h_loc_3077 : uniform_polynomial_criterion L (permute_configuration g R.F) (K.π / 4) :=
    h_arg_7936 _ _ _ (h_arg_7301 _ _ _ hoff fun (β : NormalizedWeightCoordinates dep × K.C) v => v (exists_valuation_adapted_coordinates K dep τ β.1, β.2))
  change K.S.hol_101 1 _
  refine (h_loc_21951 K.S).mono ((h_loc_21951 K.S).ne q) le_rfl fun P hP h_loc_3991 => ?_
  obtain ⟨E₀, h_loc_16118⟩ := extended_function_family P hP
  obtain ⟨E, hE, hind⟩ :=
    h_loc_21436 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.depends_on_right α.1 α.2) R.disjoint_span_image_1 h_loc_16118
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    finite_nilpotence_condition.is_unit_prime_mod_prime_pow h_loc_3991 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : FilteredNilpotentGenerators dep → (prime_place_data K dep → ℤ) → ℤ := fun β => (sl.exists_integer_function u β).choose
  let Y : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → K.C → prime_place_data K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (exists_countable_compatible_extension R.I c)
  let w : NormalizedWeightCoordinates dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1.1)
  let s : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I → NormalizedWeightCoordinates dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 R.I →
      (NormalizedWeightCoordinates dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (NormalizedWeightCoordinates dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate hE.1 hind e
  let E₁ : NormalizedWeightCoordinates dep × K.C → characteristic_locus → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (PrimeLocalAnalysis.fin_110 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.exists_integer_function u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (PrimeLocalAnalysis.fin_110 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => PrimeLocalAnalysis.FiniteMeasureModels.apply_extension_projection (R.left_depends_on_primes x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (PrimeLocalAnalysis.fin_110 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (PrimeLocalAnalysis.fin_110 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((transform_relation_coeffs K dep τ u (fun α => R.Z (α, I) ω) (exists_valuation_adapted_coordinates K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (PrimeLocalAnalysis.fin_110 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_loc_9427 : modular_observable_condition ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_loc_11752 : modular_observable_condition ((P.1 : ℕ) ^ n) (permute_configuration g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_arg_5194 _ _ _ E₁ _ (K.π / 4) h_loc_9427 h_loc_3077
  have hloc : ∀ β, Loc (permute_configuration g R.F β) := fun β => (R.finite_index_condition_3.1 (exists_valuation_adapted_coordinates K dep τ β.1, β.2)).prime_power_lift_condition_reindex g
  have h_loc_13482 := h_arg_9680 _ (permute_configuration g R.F) E₁ _ h_loc_11752 hloc g⁻¹
  have hlo_120 : permute_configuration g⁻¹ (permute_configuration g R.F) = R.F := by
    funext β
    change prime_power_lift_condition_reindex (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hlo_120] at h_loc_13482
  refine ⟨fun α => prime_power_lift_condition_reindex g⁻¹ (E₁ α), h_arg_12273 _ _ _ _ _ h_loc_13482 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => prime_power_lift_condition_reindex g ((fun α => prime_power_lift_condition_reindex g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change prime_power_lift_condition_reindex (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
