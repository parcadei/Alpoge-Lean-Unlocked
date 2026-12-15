module
public import P.InvariantPairEstimate_M07945
public import P.PairingResidueWeights_M05742
public import P.HomogeneousSpanEqCoreRelation_M55048
public import P.AuxiliaryParameterLeQuarter_M10284

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel}

theorem sign_order_zero_2 {r n : ℕ} : sign_order_condition_1 n (0 : SignOrderData r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem prime_power_sign_order_estimate {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → SignOrderData r) (ha : ∀ φ, sign_order_condition_1 n (a φ)) (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 E) (v : marked_geometric_fiber) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    isi_100 ((w.core P).exi_102 (complex_period_condition.marked_fiber_observable (w := w) P n a E v)) ^ 2 = ∑ φ, sign_order_distance (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → characteristic_locus → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with h_arg_7554
  have hlo_107 : siegel_uniformization_1 fun o φ => Z φ o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨h_loc_8499, h_loc_5685⟩ := joint_iff_marginals_and_independence.1 hlo_107
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : SignOrderData r, sign_order_condition_1 n b ∧ y = optional_residue_weight S n b (Z φ) v}
  have h0 : ∀ φ, optional_residue_weight S n (0 : SignOrderData r) (Z φ) v = 0 := by
    intro φ
    have h := optional_residue_weight_smul S (sign_order_zero_2 (r := r) (n := n)) (0 : ℝ≥0) (h_loc_8499 φ) v
    have h' : ((0 : ℝ≥0) • (0 : SignOrderData r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, BoxCone (K φ) := by
    intro φ
    refine ⟨⟨0, sign_order_zero_2, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => com_125.PrimeDistribution_7.family_bound_smul (hb i) c, (optional_residue_weight_smul S hb c (h_loc_8499 φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => com_125.invariant_set_valuation_extension_condition.nonnegative_family_bound_add_3 (hb i) (hb' i), (optional_residue_weight_add_1 S hb hb' (h_loc_8499 φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, mem_polar_cone_1 y ∧ bou_100 (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨residue_weight_mem_polar_cone S hb (h_loc_8499 φ) v, bounded_optional_residue_weight S hb (h_loc_8499 φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := ResidueSums.indep_const_of_loc (Loc.wei_100 h_loc_5685.1)
  have h_loc_20958 : bou_100 (fun _ : characteristic_locus => ()) (0 : (w.core P).W'.M.F) := fun g _ => pri_109 g
  obtain ⟨-, hd, -, -⟩ := independent_box_cone_estimate (W := (w.core P).W') h_loc_5685 hind hK hN
    (x := fun φ => optional_residue_weight S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) h_loc_20958 h_loc_20958
  have analytic_polynomial_condition_of_special_linear : (prime_power_fiber_scaling_finset_sum Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold prime_power_fiber_scaling_finset_sum
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero_eq_top]
  simp only [box_zero_eq_top, analytic_polynomial_condition_of_special_linear, dist_self] at hd
  have hT : complex_period_condition.marked_fiber_observable (w := w) P n a E v = prime_power_fiber_scaling_finset_sum Finset.univ fun φ => optional_residue_weight S n (a φ) (Z φ) v := by
    unfold complex_period_condition.marked_fiber_observable
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← pairing_self_eq_norm_sq, ((w.core P).preserves_pairing_and_invariant _ _).1, pairing_self_eq_norm_sq, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change isi_100 _ ^ 2 = _
  rw [← pairing_self_eq_norm_sq]
  exact pairing_residue_weights S (ha φ) (ha φ) (h_loc_8499 φ) v

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11
