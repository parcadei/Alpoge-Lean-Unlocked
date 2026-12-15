module
public import P.UltrascaleValuationFamily_M97227
public import P.UltrascaleBallResidueEstimate_M93504
public import P.FiltrationPairCompatible_M37892
public import P.FiniteBallBoundMono_M25350
public import P.ResidueMapPreservesInvariants_M61309
public import P.NormFinsetSumLe_M33164
public import P.DisjointOfIndexNe_M04793
public import P.BoundedParameterSetOfLoc_M68071
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace InfinitePlaceMeasure

theorem ball_pair_weight_is_ball_bound (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.is_ball_bound (g.ball_pair_weight i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.tendsto_centered_value_log i →
      ∀ i', (g.tendsto_centered_value_log i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjoint_of_index_ne hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem uniformization_coordinate_bound {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension D (Alg_100 γ)} (hX : siegel_uniformization_1 fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : siegel_uniformization_1 fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, mem_of_coordinate_extension D (Alg_100 γ)) →+ (∀ α, mem_of_coordinate_extension D (Alg_100 (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => mem_of_coordinate_extension D (Alg_100 γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => mem_of_coordinate_extension D (Alg_100 γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => mem_of_coordinate_extension D (Alg_100 γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact siegel_uniformization_1.comp hX (prime_condition_of_surjective f hsurj)

end InfinitePlaceMeasure

open InfinitePlaceMeasure in
theorem exists_galois_ball_exponent (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    ∀ (k : residue_coordinate_space) (is_degree_bound analytic_continuity_principle_1 : FilteredNilpotentGenerators), (∀ γ, prime_power_lift_condition_reindex k (X γ) = extend_coordinate_family w X pos W γ) → (∀ α, prime_power_lift_condition_reindex k (W α) = W α) →
      is_degree_bound.Is (fun o α => X (pos α) o) → analytic_continuity_principle_1.Is (fun o α => W α o) → analytic_continuity_principle_1.filtered_generator_condition (fun o γ => X γ o) →
      is_degree_bound.filtered_generator_condition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.SmallRangeSequence fun α => Alg_100 (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos fun α => X (pos α))) →
      Mri_100.weighted_witt_matrix_condition (analytic_continuity_principle_1.top (w.A.res p.1.P)) (analytic_continuity_principle_1.exi_106 (w.A.res p.1.P)) u ∧ matrix_family_bilinear_form u (analytic_continuity_principle_1.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P))) (u ⊞₂ analytic_continuity_principle_1.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        Mri_100.weighted_witt_matrix_condition (is_degree_bound.top (w.A.res p.1.P)) (is_degree_bound.exi_106 (w.A.res p.1.P)) u ∧ (∀ C, residue_coordinate_condition w p W C → 0 ≤ matrix_family_bilinear_form u C) ∧
        isi_100 u ≤ measure_eq_2 ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := ultrascale_ball_residue_estimate hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_590 h_arg_5129
    hpos u hu
  have h_loc_22210 := K.hundred_le_parameter
  rcases hu with rfl | rfl
  · have hT : k • analytic_continuity_principle_1.top (w.A.res p.1.P) = analytic_continuity_principle_1.top (w.A.res p.1.P) := by
      rw [FilteredNilpotentGenerators.Is.top h_mem_1894, smul_local_observable k h_mem_1894.exists_column_choice_for_det_product]
      congr 1
      funext o α
      exact congrFun (h_loc_1877 α) o
    refine ⟨(Mri_100.compatible_ring_filtrations.filtration_split_iff (filtration_pair_compatible _ analytic_continuity_principle_1) 0).2 (by simp), by simp, ?_,
      (Mri_100.compatible_ring_filtrations.filtration_split_iff (filtration_pair_compatible _ is_degree_bound) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [zero_box_add_1, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.ramification_index_pos.le
    · rw [prime_local_map_zero]
      positivity
  · have h_lt_565 : siegel_uniformization_1 fun o α => X (pos α) o := uniformization_coordinate_bound hG.measure_data_identity hG.inj
    have h_loc_11246 : ∀ α, siegel_uniformization_1 (X (pos α)) := fun α => (joint_iff_marginals_and_independence.1 h_lt_565).1 α
    obtain ⟨Λ₁, h_arg_4981, -⟩ := K.good κ (fun α => Alg_100 (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.field_range_le_of_ratios_generate (fun α => X (pos α)) = K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos (fun α => X (pos α)) :=
      h_arg_4981 _ h_lt_565
    have hP2 : 2 ≤ place_index p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ measure_eq_2 := by
      have h2 : (2 : ℝ) ≤ place_index p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (place_index p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ measure_eq_2 := K.sum_compl_coordinates_pow_nonneg
    have shear_error_le_max : ∀ α, isi_100 (Λ₁.part α (X (pos α))) ≤ measure_eq_2 ^ 2 := by
      intro α
      have hs := Λ₁.norm_sq_eq_step_sum α (X (pos α)) (h_loc_11246 α)
      have hn := K.dim_mul_log_height_le
      have hx := matrix_norm_nonneg (Λ₁.part α (X (pos α)))
      have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have h_diff_20 : (Fintype.card w.D : ℝ) ^ 2 ≤ measure_eq_2 ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * measure_eq_2 ^ 2 * measure_eq_2 := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * measure_eq_2 := hm
          _ ≤ 2 * measure_eq_2 ^ 2 * measure_eq_2 := by nlinarith
      have h4 : isi_100 (Λ₁.part α (X (pos α))) ^ 2 ≤ (measure_eq_2 ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have h_loc_6445 : isi_100 (K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos (fun α => X (pos α))) ≤ measure_eq_2 ^ 3 := by
      rw [← e₁]
      calc isi_100 (Λ₁.field_range_le_of_ratios_generate (fun α => X (pos α))) ≤ ∑ α, isi_100 (Λ₁.part α (X (pos α))) := by
            unfold FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate
            exact GaloisSubgroups_1.norm_finset_sum_le_1 w _ _
        _ ≤ ∑ _α : κ, measure_eq_2 ^ 2 := Finset.sum_le_sum fun α _ => shear_error_le_max α
        _ = Fintype.card κ * measure_eq_2 ^ 2 := by simp
        _ ≤ measure_eq_2 * measure_eq_2 ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = measure_eq_2 ^ 3 := by ring
    obtain ⟨Λ', h_loc_14615, -⟩ := K.good ν Alg_100 pos hG.inj hpos
    have e' : Λ'.field_range_le_of_ratios_generate X = K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos (fun α => X (pos α)) := h_loc_14615 X h_lt_565
    have bounded_field_representation_one : (1 : ℝ) ≤ padic_place_weight p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, nonnegative_function_family_bound sc.n (scaled_ball_weight g (K.iA α) (padic_place_weight p)) ∧ g.is_ball_bound (scaled_ball_weight g (K.iA α) (padic_place_weight p)) ∧
        ∀ m μ, scaled_ball_weight g (K.iA α) (padic_place_weight p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := log_sub_le_weight_integral g (K.iA α) bounded_field_representation_one
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.one_le_parameter hm)⟩,
        ball_pair_weight_is_ball_bound g (K.log_place_bound α), h2⟩
    have h0 : nonnegative_function_family_bound sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.is_ball_bound (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have h_loc_4346 : ∀ i, nonnegative_function_family_bound sc.n (FlatUltrafilterModel.galois_reindex_weights pos σ (fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p)) i) ∧
        g.is_ball_bound (FlatUltrafilterModel.galois_reindex_weights pos σ (fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p)) i) ∧
        ∀ m μ, FlatUltrafilterModel.galois_reindex_weights pos σ (fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p)) i m μ ≤ 1 := by
      intro i
      unfold FlatUltrafilterModel.galois_reindex_weights
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : UltrascaleValuationFamily K Alg_100 (FlatUltrafilterModel.galois_reindex_weights pos σ fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p)) Λ' X pos ω W :=
      { self_le := le_rfl
        paired_bounds := ⟨h_loc_4346, hG.paired_bounds.2⟩
        card := hG.card
        measure_data_identity := hG.measure_data_identity
        fiber_value_sq_eq_sum_sq_mul_pairing := by
          rw [e']
          have h3 := matrix_norm_nonneg (K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos (fun α => X (pos α)))
          calc isi_100 (K.U.small_range_observable (fun α => Alg_100 (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (measure_eq_2 ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 h_loc_6445 2
            _ = measure_eq_2 ^ 6 := by ring
        inj := hG.inj
        inherited_identity := hG.inherited_identity
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, abv_100⟩ :=
      hc₀ c hc cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 _ _ Λ' X pos ω W hG' k is_degree_bound analytic_continuity_principle_1 h_loc_312 h_loc_1877 hBX h_mem_1894 h_arg_590 h_arg_5129
    rw [← e']
    refine ⟨h1, h2, h3, h5, abv_100, ?_⟩
    rw [(PlaceMeasure_3.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, e']
    exact h_loc_6445

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
