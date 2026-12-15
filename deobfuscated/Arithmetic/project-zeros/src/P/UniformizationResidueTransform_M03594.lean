module
public import P.AdjointInvariantProjector_M93831
public import P.UniformFamilyProfileBound_M99911
public import P.EventuallyMaskedProjectorBound_M77551
public import P.ExistsFrameThresholdOfGaloisMeasure_M52893
public import P.PairingQuadraticBound_M84256
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformIntervalExpBound_M94676
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ExistsResidueProjectorThreshold_M11275
public import P.ExistsMaskedPrimeFamilyThreshold_M79683

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace ResidueIntegration_3

section Helpers

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' bounded_range_condition : σ → ℕ)
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem padic_condition_factorization_coordinates : padic_coefficient_condition (factorization_residue_coordinates N ch q q' bounded_range_condition) := by
  intro c
  let e : {p : OppositeUnipotentFactorization N ch q bounded_range_condition × reindexed_fiber_set N ch q q' // factorization_residue_coordinates N ch q q' bounded_range_condition p = c} ≃
      (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (bounded_range_condition k.1.1)) ×
        (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) :=
    { toFun := fun p => (fun k => (p.1.1 k).2, p.1.2.1)
      invFun := fun ex => ⟨(fun k => (c k.1 - (((ex.1 k).val : ℕ) : ZMod (q k.1.1)) -
          ((bounded_range_condition k.1.1 * (ex.2 k).val : ℕ) : ZMod (q k.1.1)), ex.1 k), ex.2, fun k => c k.1), by
        funext k
        by_cases h : k.1 ∈ ch
        · simp only [factorization_residue_coordinates, dif_pos h]
          abel
        · simp only [factorization_residue_coordinates, dif_neg h]⟩
      left_inv := by
        rintro ⟨⟨C, X', Z⟩, rfl⟩
        refine Subtype.ext (Prod.ext (funext fun k => Prod.ext ?_ rfl) (Prod.ext rfl (funext fun k => ?_)))
        · simp only [factorization_residue_coordinates, dif_pos k.2]
          abel
        · simp only [factorization_residue_coordinates, dif_neg k.2]
      right_inv := fun ex => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun k : σ × Fin N => k.1 ∈ ch) fun k => ZMod (q k.1))]
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_mul_distrib]
  ring

theorem padic_condition_fst {Γ Δ : Type} [Fintype Γ] [Fintype Δ] : padic_coefficient_condition (Prod.fst : Γ × Δ → Γ) := by
  intro c
  let e : {p : Γ × Δ // p.1 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(c, d), rfl⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem weighted_sum_le_prime_incidence {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ)
    (ch : Finset σ) (hA : ∀ j, A j ⊆ ch) (d L : σ → ℝ) (hd : ∀ α, 0 ≤ d α)
    (hL : ∀ α ∈ ch, L α ≤ Real.log (prime_incidence_weight Q A α)) :
    ∑ α ∈ ch, d α * L α ≤ ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
  have hsplit : ∀ α, Real.log (prime_incidence_weight Q A α) =
      ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), Real.log (Q j) := by
    intro α
    unfold prime_incidence_weight
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Q j).2.ne_zero
  calc ∑ α ∈ ch, d α * L α ≤ ∑ α ∈ ch, d α * Real.log (prime_incidence_weight Q A α) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hL α hα) (hd α)
    _ = ∑ α ∈ ch, ∑ j ∈ Finset.univ.filter (fun j => α ∈ A j), d α * Real.log (Q j) := by
        simp only [hsplit, Finset.mul_sum]
    _ = ∑ j, ∑ α ∈ A j, d α * Real.log (Q j) := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := A)]
        intro α j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨hA j h, h⟩⟩
    _ = ∑ j, Real.log (Q j) * ∑ α ∈ A j, d α := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _

end Helpers

end ResidueIntegration_3

section invariant_pair_family

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' bounded_range_condition : σ → ℕ)

abbrev prime_measure_space_1 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (bounded_range_condition k.1.1)

abbrev measure_coordinate : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def lift_residue_coordinates (p : prime_measure_space_1 N ch q bounded_range_condition × measure_coordinate N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((bounded_range_condition k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem uniformization_residue_transform (Z : characteristic_locus → prime_measure_space_1 N ch q bounded_range_condition × measure_coordinate N ch q q') (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 fun o => lift_residue_coordinates N ch q q' bounded_range_condition (Z o) :=
  siegel_uniformization_1.comp int_109 (ResidueIntegration_3.padic_condition_factorization_coordinates N ch q q' bounded_range_condition)

theorem siegel_uniformization_fst_2 (Z : characteristic_locus → prime_measure_space_1 N ch q bounded_range_condition × measure_coordinate N ch q q') (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 fun o => (Z o).1 :=
  siegel_uniformization_1.comp int_109 ResidueIntegration_3.padic_condition_fst

def lift_invariant_family {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) : Inv_100 w (measure_coordinate N ch q q') :=
  Inv_100.proj (Inv_100.combine_siegel_families (y.exi_108 (lift_residue_coordinates N ch q q' bounded_range_condition) (uniformization_residue_transform N ch q q' bounded_range_condition))
    ((Inv_100.differential_height_data_of_coordinates_2 (Γ := prime_measure_space_1 N ch q bounded_range_condition) ρ).exi_108 Prod.fst (siegel_uniformization_fst_2 N ch q q' bounded_range_condition)))

end invariant_pair_family

theorem exists_masked_projector_exponent (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.InvariantPairApproximation sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ResidueCellEstimate w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 X →
        |isi_100 ((ζ' α h).Y X) ^ 2 - profile_comparison sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : characteristic_locus → ∀ k : σ × Fin N, ZMod (q k.1), siegel_uniformization_1 X → w.WeightedFiberEstimate (y.Y X) R D o ∧
        dist (y.Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (bounded_range_condition : σ → ℕ) (_ : ∀ α, NeZero (bounded_range_condition α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (bounded_range_condition α) P) ∧
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (bounded_range_condition α)) ∧
      ∀ Z : characteristic_locus → measure_coordinate N ch q q', siegel_uniformization_1 Z →
        dist ((lift_invariant_family N ch q q' bounded_range_condition y (S ^ 10).toNNReal).Y Z)
            ((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
              (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.WeightedFiberEstimate ((lift_invariant_family N ch q q' bounded_range_condition y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, family_mass sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨coordinate_field_const, hP⟩ := eventually_masked_projector_bound hH
  obtain ⟨pre_100, hI⟩ := ResidueIntegration_3.exists_residue_projector_threshold hH
  obtain ⟨cH, h_loc_19150⟩ := ResidueIntegration_3.exists_masked_prime_family_threshold hH
  obtain ⟨c, h_loc_21733, h_mem_2316, h_mem_1800, hc1⟩ : ∃ c : ℕ, coordinate_field_const ≤ c ∧ pre_100 ≤ c ∧ cH ≤ c ∧ 1 ≤ c :=
    ⟨max (max coordinate_field_const pre_100) (max cH 1), by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_loc_4049 σ _ _ N a q Ω _ h_le_5518 J M hM h_loc_5093 h_arg_14174 ch q' _ h_arg_8434 h_loc_10235 ζ' hζ' y R D o ε hy hR1 hRT
    hD0 h_loc_12926 h_le_1001 h_le_1058 hε0 congruent_one_pow
  obtain ⟨m, Q, A, hm, h_inj_136, h_loc_21966, h_le_6457, hA, hb, height_bound_prod⟩ :=
    hP c h_loc_21733 w hw sc g S z h_loc_4049 σ N a q Ω h_le_5518 J ch q' (fun α => NeZero.one_le) h_loc_10235
  have h_subset_22 : ∀ j, A j ⊆ ch := fun j => by rw [hA j]; exact Finset.filter_subset _ _
  let bounded_range_condition : σ → ℕ := fun α => if α ∈ ch then prime_incidence_weight Q A α else 1
  have h_ne_zero_643 : ∀ α, bounded_range_condition α ≠ 0 := by
    intro α
    by_cases h : α ∈ ch
    · simp only [bounded_range_condition, if_pos h, prime_incidence_weight]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => (Q j).2.ne_zero
    · simp only [bounded_range_condition, if_neg h]
      exact one_ne_zero
  haveI h_arg_1158 : ∀ α, NeZero (bounded_range_condition α) := fun α => ⟨h_ne_zero_643 α⟩
  have h_mem_1806 : ∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α := fun α h => if_pos h
  have h_le_3126 : sc.T < sc.lo := by
    obtain ⟨_, _, _, h_loc_22088, h_le_6179, _⟩ := h_loc_4049.log_terms_le_fractional_powers
    have hT := sc.hundred_le_thirtieth_power
    have hc0 : c ≠ 0 := by omega
    have h1 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) hc0
    have hβ : sc.T ≤ g.β := h1.trans h_loc_22088
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by nlinarith) hc0
    nlinarith
  have hcop : ∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (bounded_range_condition α) P := by
    intro α hα P hP'
    rw [h_mem_1806 α hα]
    unfold prime_incidence_weight
    apply Nat.Coprime.prod_left
    intro j _
    rw [Nat.coprime_primes (Q j).2 P.2]
    intro h_loc_5482
    have h1 : ((Q j : ℕ) : ℝ) ≤ sc.T := (h_loc_21966 j).2
    have h2 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.exists_computable_growth_exponent P hP').1
    have h3 : ((Q j : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by exact_mod_cast h_loc_5482
    linarith
  have hb1 : ∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α := fun α h => by
    rw [h_mem_1806 α h]; exact (height_bound_prod α h).1
  refine ⟨bounded_range_condition, h_arg_1158, hcop, hb1, fun α h => by rw [h_mem_1806 α h]; exact (height_bound_prod α h).2, fun Z int_109 => ?_⟩
  obtain ⟨C, hC, h_loc_4594⟩ := exists_independent_subset_rank_bound (ResidueIntegration_3.OppositeUnipotentFactorization N ch q bounded_range_condition) int_109.1
  have h_loc_21661 : siegel_uniformization_1 (exi_114 C Z) := uniform_pair_iff.mpr ⟨hC, int_109, h_loc_4594⟩
  have h_le_1763 : (lift_invariant_family N ch q q' bounded_range_condition y (S ^ 10).toNNReal).Y Z =
      filtration_level_condition_bounded_filtration_map Z (ResidueIntegration_3.pre N ch q q' bounded_range_condition y (S ^ 10).toNNReal C Z) := by
    rw [lift_invariant_family, Inv_100.proj_coordinate_eq _ C Z h_loc_21661]
    rfl
  rw [h_le_1763]
  refine ⟨hI c h_mem_2316 w hw sc g S z h_loc_4049 σ N a q Ω h_le_5518 J M hM h_loc_5093 h_arg_14174 ch q' h_arg_8434 h_loc_10235 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_loc_12926 h_le_1001 h_le_1058 hε0 congruent_one_pow bounded_range_condition hcop hb1 C Z h_loc_21661, ?_⟩
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono _ (h_loc_19150 c h_mem_1800 w hw sc g S z h_loc_4049 σ N a q Ω h_le_5518 J M hM h_loc_5093 h_arg_14174 ch q' h_arg_8434 h_loc_10235 ζ' hζ' y R D o ε hy hR1
    hRT hD0 h_loc_12926 h_le_1001 h_le_1058 hε0 congruent_one_pow m Q A hm h_inj_136 h_loc_21966 h_le_6457 h_subset_22 hb bounded_range_condition h_mem_1806 hcop hb1 C Z h_loc_21661) le_rfl ?_ le_rfl
  have exists_normalized_moment_derivative : ∀ α, 0 ≤ family_mass sc.n (a α) := fun α =>
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => NNReal.coe_nonneg _
  have hL := ResidueIntegration_3.weighted_sum_le_prime_incidence Q A ch h_subset_22 (fun α => family_mass sc.n (a α))
    (fun α => Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) exists_normalized_moment_derivative
    (fun α h => (height_bound_prod α h).2)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have := mul_le_mul_of_nonneg_left hL hN
  linarith

end ExtendedRiemannHypothesis_1
