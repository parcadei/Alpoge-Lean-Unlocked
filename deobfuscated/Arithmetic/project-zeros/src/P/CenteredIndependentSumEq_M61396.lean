module

public import P.AdjointInvariantProjector_M93831
public import P.ApproximationExponentLeInvPow_M27847
public import P.EquivariantPrimeFamilyBound_M76414
public import P.FinitePolynomialSystemEstimate_M66763
public import P.FinsetSumMem_M44888
public import P.DistEqCoordinateDist_M25890
public import P.NonnegOfInvariantApproximation_M63565
public import P.CharacteristicFamilyPostcomp_M47067
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.UniformizationCoord_M01095
public import P.SymplecticSimilitudeProductTransport_M95100
public import P.IterateSatisfiesMask_M51289
public import P.EqZeroOfDerivationRelation_M87397

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.PrimeLocalMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def pi_prod_equiv_prod_pi_symm {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def split_residue_coordinate {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem joint_observable_residue_coordinates (Ω : σ → ℕ) (P : ℕ) {E : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : siegel_uniformization_1 E) : joint_observable_condition fun α ω => split_residue_coordinate Ω P α (E ω) := by
  have h1 : siegel_uniformization_1 fun ω α => ((E ω).1 α, (E ω).2 α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (pi_prod_equiv_prod_pi_symm _ _)
  have h2 : joint_observable_condition fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((joint_iff_marginals_and_independence (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact characteristic_family_postcomp h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem equivariant_residue_filtration (A : DenseRationalPlaceSystem) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    EquivariantFiltrationAssignment (fun E : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      com_125.exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => split_residue_coordinate Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => split_residue_coordinate Ω P α (E ω) := fun α => hE.1.comp (split_residue_coordinate Ω P α)
    unfold com_125.exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (hL α)]
    rfl
  · exact mem_polar_cone_of_eq_zero A.prod (projection_component_eq_zero (fun α => hE.1.comp (split_residue_coordinate Ω P α)) s)

theorem residue_filtration_apply (A : DenseRationalPlaceSystem) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : siegel_uniformization_1 E) :
    satisfies_masked_bounds A (com_125.exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => split_residue_coordinate Ω P α (E ω)) s) :=
  FiniteFamilies_7.iterate_satisfies_mask _ (joint_observable_residue_coordinates Ω P hE) s

theorem centered_independent_sum_eq (w : FlatUltrafilterModel) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z k) (u k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar int_109 (x := u) fun k => ⟨mem_polar_cone_of_eq_zero w.A.prod (hu k).1, (hu k).2⟩
  exact sum_character_prod_univ_right hK u hmem


theorem rank_one_family_scale_bound_1 (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, characteristic_locus → ZMod (q α), siegel_uniformization_1 (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.invariant_approximation_element J X) ≤ ε') →
      (∀ X : ∀ α, characteristic_locus → ZMod (q α), siegel_uniformization_1 (fun ω α => X α ω) → isi_100 (w.invariant_approximation_element J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (valuation_weight_1 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ valuation_weight_1 P) →
      (∀ P, 0 ≤ valuation_weight_1 P) → (∀ P, valuation_weight_1 P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
    ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.local_divisor_weight ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * valuation_weight_1 P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * valuation_weight_1 P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, h_le_822⟩ := galois_ball_scale_estimate hH (finite_polynomial_system_estimate hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g h_loc_2028 σ _ _ h_loc_23734 S h_finite_53 hi h_arg_7052 q _ z hq hqz h_loc_16434 J R D ε' ζ hR1 h_loc_21504 hζ Ω h_loc_5753 h_le_8036 h_loc_12415
    Ps h_arg_14544 s valuation_weight_1 hs h_mem_1607 h_loc_15991 h_le_2743 N hN1 δ hδ hδ1 X hU ν hνs h_loc_21403
  have h_loc_12225 : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg tangent_size_one_of_height_axioms) (hqz α)
  let four_to_nine_index : (characteristic_locus → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.invariant_approximation_element J fun α ω => E ω α
  let tt : Nat.Primes → (characteristic_locus → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    com_125.exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => split_residue_coordinate (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * valuation_weight_1 P * Real.sqrt (Fintype.card σ * z)
  have hlo_102 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (characteristic_locus → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, siegel_uniformization_1 G → (r G).mul_volume_ball_le_lintegral_of_circle_average = 0) ∧ (P ∈ Ps → ∀ (E : characteristic_locus → ∀ α, ZMod (q α))
        (E' : characteristic_locus → ∀ _ : σ, Fin 1) (G : characteristic_locus → Θ), siegel_uniformization_1 (exi_114 (exi_114 E E') G) →
        γ P ≤ (w.A.pl P).b (four_to_nine_index E) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (tt P (exi_114 E E') ⊞₂ r G)) ∧
        isi_100 (tt P (exi_114 E E') ⊞₂ r G) ≤ ϱ P ∧ isi_100 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, ist_101, ite_101, r, hr, hr0, hm⟩ := h_le_822 w sc g h_loc_2028 σ h_loc_23734 S h_finite_53 hi h_arg_7052 q z hq hqz h_loc_16434 J Ω h_loc_5753
        h_le_8036 h_loc_12415 P (h_arg_14544 P hP) (fun α => s α P) (valuation_weight_1 P) (fun α => hs α P) (fun α => h_mem_1607 α P) (h_loc_15991 P)
        (h_le_2743 P) (fun _ => 1) h_loc_12225
      exact ⟨Θ, ist_101, ite_101, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.hundred_le_thirtieth_power]
      obtain ⟨Θ, ist_101, ite_101, r, hr, hr0, -⟩ := h_le_822 w sc g h_loc_2028 σ h_loc_23734 S h_finite_53 hi h_arg_7052 q z hq hqz h_loc_16434 J Ω h_loc_5753
        h_le_8036 h_loc_12415 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (valuation_weight_1 P) (fun α => hs α P) (fun α => h_mem_1607 α P)
        (h_loc_15991 P) (h_le_2743 P) (fun _ => 1) h_loc_12225
      exact ⟨Θ, ist_101, ite_101, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ h_loc_19442 iN r hr hr0 hm using hlo_102
  let _ : ∀ P, Fintype (Θ P) := h_loc_19442
  have _ : ∀ P, Nonempty (Θ P) := iN
  let sequence_index_bound : Fin N → characteristic_locus → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_loc_7291 : Fin N → characteristic_locus → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let lie_adjoint_matrix : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU lie_adjoint_matrix
  have h_loc_10156 := (joint_iff_marginals_and_independence (E := fun k ω => X k ω)).mp hU
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := h_loc_10156.1
  have h_loc_6260 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => tt P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) := by
    intro P hP
    have hreg := centered_independent_sum_eq w h_loc_10156.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((valuation_condition_of_local_1 (A := w.A) ((h_loc_10156.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).projection_eq_zero_of_galois,
        (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc ((h_loc_10156.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have combine_arithmetic_bounds : ∀ i, (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (exi_114 (sequence_index_bound i) (h_loc_7291 i)) := by
      intro i
      show _ = prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α P).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => split_residue_coordinate (v := fun _ => 1) Ω (P : ℕ) α (sequence_index_bound i ω, h_loc_7291 i ω))
      congr 1
      funext α
      congr 1
      apply valuation_matrix_eq_of_same_fibers
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [h_loc_21403 P hP, hreg]
    congr 1
    exact congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext combine_arithmetic_bounds)
  have h_loc_9239 : w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X = prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i) :=
    centered_independent_sum_eq w h_loc_10156.2 _ fun k => ⟨(J k.1).mean (X k) (h_loc_3096 k), (J k.1).fix (X k) (h_loc_3096 k)⟩
  have h_loc_23063 : Eqv four_to_nine_index := by
    intro g' E hE
    show g' • prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ne_zero_772 : ∀ E, siegel_uniformization_1 E → (four_to_nine_index E).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun E hE =>
    w.projection_sum_eq_zero_1 Finset.univ _ fun α _ => (J α).mean _ ((joint_iff_marginals_and_independence (E := fun α ω => E ω α)).mp hE |>.1 α)
  obtain ⟨y, hy1, hy2, h_loc_18248⟩ := equivariant_prime_family_bound w hI Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => h_loc_21504 (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => equivariant_residue_filtration w.A Ω P _) (fun P E hE => residue_filtration_apply w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 sequence_index_bound h_loc_7291
    hUs ν hνs h_loc_6260
  refine ⟨y, hy1, ?_, h_loc_18248⟩
  rw [h_loc_9239]
  exact hy2

end ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.PrimeLocalMeasure
