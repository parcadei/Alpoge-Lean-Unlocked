import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ExistsAnalyticInverseAdd_M15258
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

def split_empty_index_equiv (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end finite_nilpotence_condition

theorem measure_prime_condition_holds : core_extension := by
  intro h_loc_21951 hNames h_loc_20273 h_arg_3926 h_loc_11661 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_arg_1469, -, -, -, h_arg_7301, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, h_arg_9680,
    -, -, -, -, h_arg_7936, -, h_arg_12273, -⟩ := residue_measure_theorem
  have h_loc_21436 : IntegralZeroSetBounds.exists_independent_modular_observables := IntegralZeroSetBounds.InseparableResidueComparison.prime_power_residue_family_condition.zmod_condition_of_residue_measure residue_measure_theorem
  have partial_derivative_relations := h_loc_20273 K dep τ hN hS
  have sl := h_arg_3926 K dep τ hN hS
  have hπ : 0 < K.π := hN.analytic_component_size.1
  have h_loc_2022 := PrimeLocalAnalysis.FiniteMeasureModels.finite_coordinate_projection_depends_on
  have card : Fintype.card (NormalizedWeightCoordinates dep) ≤ K.Q ^ 60 :=
    partial_derivative_relations.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.hundred_le_Q]) (by norm_num))
  have h_loc_20466 := ((h_loc_11661 K hN).1 _ _ 1 (h_arg_1469 R.Z _ 0 R.finite_index_condition_3 ⟨fun α : NormalizedWeightCoordinates dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have h_loc_15968 := ((h_loc_11661 K hN).1 _ _ 1 (h_arg_1469 _ _ 0 R.adapted_coordinate_data (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : NormalizedWeightCoordinates dep × K.C → augmented_index_sum := fun β ω => cont_diff_at_complex_linear_apply (lift_exponent_transform (transform_relation_coeffs K dep τ u)) R.Z (exists_valuation_adapted_coordinates K dep τ β.1, β.2) ω
  have h_loc_3077 : uniform_polynomial_criterion L (permute_configuration g R.F) (K.π / 4) :=
    h_arg_7936 _ _ _ (h_arg_7301 _ _ _ hoff fun (β : NormalizedWeightCoordinates dep × K.C) v => v (exists_valuation_adapted_coordinates K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = transform_relation_coeffs K dep τ u (fun x => R.Z (x, ∅) ω) (exists_valuation_adapted_coordinates K dep τ α) := fun _ _ => by
    simp [L, cont_diff_at_complex_linear_apply, lift_exponent_transform]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.hol_101 1 _
  refine (h_loc_21951 K.S).mono ((h_loc_21951 K.S).ne q) le_rfl fun P hP h_loc_3991 => ?_
  obtain ⟨S₀, h_loc_5334⟩ := h_loc_15968 P hP
  obtain ⟨S, J, hS₁, lift_residue_coordinates_2, weighted_characteristic_integral⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.disjoint_span_image_1.mono_left R.side.1).symm⟩) h_loc_5334
  rw [Finset.disjoint_union_left] at lift_residue_coordinates_2
  obtain ⟨E₀, h_loc_16118⟩ := h_loc_20466 P hP
  obtain ⟨E, hE, hind⟩ := h_loc_21436 _ _ (R.I ∪ J) R.I' E₀ _ R.depends_on_right (Finset.disjoint_union_left.2 ⟨R.disjoint_span_image_1, lift_residue_coordinates_2.2.symm⟩) h_loc_16118
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := finite_nilpotence_condition.is_unit_prime_mod_prime_pow h_loc_3991 n
  choose fs pairing_sub_left using sl.exists_integer_function u
  let e : PrimeLocalAnalysis.FiniteMeasureModels.finite_configuration_1 (R.I ∪ J) → (NormalizedWeightCoordinates dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (NormalizedWeightCoordinates dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (exists_countable_compatible_extension (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate hE.1 hind e
  generalize h_loc_9427 : (fun ω => e (PrimeLocalAnalysis.fin_110 (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (exists_countable_compatible_extension (R.I ∪ J) (PrimeLocalAnalysis.fin_110 (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => PrimeLocalAnalysis.FiniteMeasureModels.apply_extension_projection
            ((R.left_depends_on_primes x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, pairing_sub_left, ← h_loc_9427, ← hY]
      simp [e, u, h]
    · rw [L₀, ← h_loc_9427]
      exact h _
  have h_loc_15785 : PrimeLocalAnalysis.observable_relation (fun ω l => S l ω) (PrimeLocalAnalysis.fin_110 (R.I ∪ J)) := fun _ _ e => funext fun l =>
    trace_bound_observable_of_projection ((weighted_characteristic_integral l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : NormalizedWeightCoordinates dep × K.C → characteristic_locus → ZMod ((P.1 : ℕ) ^ n) := fun l ω => finite_nilpotence_condition.split_empty_index_equiv _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : modular_observable_condition ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv (PrimeLocalAnalysis.uniform_pair_iff.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) h_loc_15785⟩)
      (finite_nilpotence_condition.split_empty_index_equiv _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, finite_nilpotence_condition.split_empty_index_equiv] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have h_loc_11752 := h_arg_5194 _ _ _ H _ (K.π / 4) hH h_loc_3077
  have hloc : ∀ β, Loc (permute_configuration g R.F β) := fun β => (R.finite_index_condition_3.1 (exists_valuation_adapted_coordinates K dep τ β.1, β.2)).prime_power_lift_condition_reindex g
  have h_loc_13482 := h_arg_9680 _ (permute_configuration g R.F) H _ h_loc_11752 hloc g⁻¹
  have hlo_120 : permute_configuration g⁻¹ (permute_configuration g R.F) = R.F := by
    funext β
    change prime_power_lift_condition_reindex (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hlo_120] at h_loc_13482
  refine ⟨fun l => prime_power_lift_condition_reindex g⁻¹ (H l), h_arg_12273 _ _ _ _ _ h_loc_13482 (by push_cast; linarith), _,
    PrimeLocalAnalysis.exi_114 E₁ (PrimeLocalAnalysis.fin_110 (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (trace_bound_observable_of_projection ((h_loc_2022 _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (trace_bound_observable_of_projection ((h_loc_2022 _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).indep_pair_reassoc
      (PrimeLocalAnalysis.indep_of_disjoint_supports (h_loc_2022 _) (h_loc_2022 _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have h_loc_4494 : weighted_witt_matrix_condition J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 lift_residue_coordinates_2.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ (H l)) = H l from congrArg (prime_power_lift_condition_reindex · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (finite_nilpotence_condition.split_empty_index_equiv _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (h_loc_4494.reindex_eq_self_of_depends_on (weighted_characteristic_integral s)) ω))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
