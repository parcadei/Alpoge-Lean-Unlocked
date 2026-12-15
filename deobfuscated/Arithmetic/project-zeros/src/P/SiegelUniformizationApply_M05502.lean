module
public import P.LargeScaleUniformEstimate_M53687
public import P.UniformizationReindex_M81307
public import P.ProductMeasureIndependence_M99286
public import P.UniformizationLocalTestBound_M41152
public import P.MeasurableFamilyIntegralComparison_M93276
public import P.ExistsEndpointMeasureThreshold_M72254

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlockMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]

theorem sum_pairs_add_unpaired (e : endpoint_order_condition Pl h_arg_11590 σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (pair_coordinate e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem stage_measure_bound_split (e : endpoint_order_condition Pl h_arg_11590 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    stage_measure_bound n st = ∑ π, stage_measure_bound n (fun i => st (pair_coordinate e π i)) + ∑ i, profile_comparison n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold stage_measure_bound
  exact sum_pairs_add_unpaired e _

theorem aggregate_weight_eq_sum_pairs (e : endpoint_order_condition Pl h_arg_11590 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    aggregate_weight e n st = ∑ π, aggregate_weight variable_change_equiv n (fun i => st (pair_coordinate e π i)) := by
  unfold aggregate_weight
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem sq_le_of_add_error {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (congruent_one_pow : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem stage_parameter_error_bound {x exists_preimage_of_mem_degree_zero S δ u M K T c : ℝ} (hT : 100 ≤ T) (prime_bound_le : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (first_period_eq : 0 ≤ M) (h_loc_10984 : M ≤ M ^ 2) (h_loc_11725 : M ≤ T) (hK1 : 1 ≤ K) (h_loc_7959 : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (h_ne_zero_861 : 0 ≤ exists_preimage_of_mem_degree_zero) (hx : x ≤ √exists_preimage_of_mem_degree_zero + δ + 60 * M * u)
    (hA : exists_preimage_of_mem_degree_zero ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg first_period_eq hK0
  have h_le_4606 : M ≤ M ^ 2 * K := le_trans h_loc_10984 (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right h_loc_10984 hK0
  have h_le_3861 : M ≤ M * K := le_mul_of_one_le_right first_period_eq hK1
  have h_le_4564 : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have h_le_3476 : M * δ ≤ M := mul_le_of_le_one_right first_period_eq hδ1
  have h_le_7579 : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : exists_preimage_of_mem_degree_zero ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : exists_preimage_of_mem_degree_zero ≤ 700 * (M * K) := by linarith
  have hsq : √exists_preimage_of_mem_degree_zero ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √exists_preimage_of_mem_degree_zero := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√exists_preimage_of_mem_degree_zero + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (√exists_preimage_of_mem_degree_zero + (δ + 60 * M * u)) ^ 2 =
      exists_preimage_of_mem_degree_zero + 2 * (δ * √exists_preimage_of_mem_degree_zero) + 120 * (M * u * √exists_preimage_of_mem_degree_zero) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt h_ne_zero_861]; ring
  have hc1 : δ * √exists_preimage_of_mem_degree_zero ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq prime_bound_le
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have h_le_4482 : 0 ≤ M * u := mul_nonneg first_period_eq hu0
  have nor_101 : M * u * √exists_preimage_of_mem_degree_zero ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq h_le_4482
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have h_le_2835 : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right h_le_4606 hu0
  have h_le_1045 : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right first_period_eq hu1) prime_bound_le
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have h_ne_zero_1243 : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have h_loc_9582 : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have h_le_1789 : M ≤ T ^ 2 := by nlinarith
  have h_le_5532 : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 prime_bound_le
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have h_ne_zero_699 : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc h_ne_zero_699
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem log_two_ratio_le {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlo_200 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h_lt_382 : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) hlo_200.le]

theorem siegel_uniformization_apply_1 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : characteristic_locus → Box Q) (hX : siegel_uniformization_1 X) (α : σ) :
    siegel_uniformization_1 fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact FiniteIndexData.uniformization_comp_1 (padic_condition_of_surjective φ hφ) X hX

theorem siegel_uniformization_pair_1 (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : characteristic_locus → Box Q) (hX : siegel_uniformization_1 X)
    (π : Pl) : siegel_uniformization_1 fun o (i : Fin 2) => X o (pair_coordinate e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (pair_coordinate e π i)) :=
    { toFun := fun x i => x (pair_coordinate e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact FiniteIndexData.uniformization_comp_1 (padic_condition_of_surjective φ (pair_coordinate_surjective e π)) X hX

end ExtendedRiemannHypothesis_1.ModularBlockMeasures

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm
open ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12 ExtendedRiemannHypothesis_1.ModularBlockMeasures

theorem exists_pair_measure_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FiniteIndexData.lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
              (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 ≤
        stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
              (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 ≤ stage_measure_bound sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
              c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨isa_101, hA⟩ := exists_single_pair_threshold hS (c₁ + 10)
  obtain ⟨coordinate_transform, hB⟩ := exists_endpoint_measure_threshold hS (c₁ + 10)
  obtain ⟨tot_100, hC⟩ := uniformization_local_test_bound (c₁ + 10)
  refine ⟨max (max isa_101 coordinate_transform) (max tot_100 100000), ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908
    σ' h_le_8010 h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs' h_le_8393 B' Z h_mem_481
  have h_loc_24499 : isa_101 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_loc_13642 : coordinate_transform ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_loc_19548 : tot_100 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : characteristic_locus → Box Q := fun o => combine_residue_families_1 (B' o) (Z o) with h_mem_1673
  have hX : siegel_uniformization_1 X := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec (exi_114 B' Z) h_mem_481
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast h_le_8010
  have h_le_1780 : 1 ≤ lo := le_trans hσ1 h_loc_18522
  have hlt_200 : 0 < hi := by linarith
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have h_loc_24633 : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨h_le_2035, h_le_7742, h_arg_1106, h_loc_2990⟩ := order_condition_slice_bound (by omega : 1 ≤ c) hCS hs h_le_1780 hhi
  have h_le_1628 : ∀ π, stage_measure_bound sc.n (fun i => st (pair_coordinate e π i)) ≤ 2 * m ∧
      0 ≤ aggregate_weight variable_change_equiv sc.n (fun i => st (pair_coordinate e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := order_condition_slice_bound (by omega : 1 ≤ c) (ultrascale_bounds_pair_reindex e hCS π)
      (fun i j μ h => hs _ j μ h) h_le_1780 hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_loc_7233
  have prime_bound_le : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have h_loc_5995 : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := log_two_ratio_le (by positivity) hlt_200 h_loc_7430
  have h_loc_24056 : ∀ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
        siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y (fun o i => X o (pair_coordinate e π i))) ^ 2 ≤
      (stage_measure_bound sc.n (fun i => st (pair_coordinate e π i)) - 2 * aggregate_weight variable_change_equiv sc.n (fun i => st (pair_coordinate e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c h_loc_24499 w sc g hR hG variable_change_equiv (fun i => st (pair_coordinate e π i)) m l L q₀ (fun i => N (pair_coordinate e π i))
      (fun i => Q (pair_coordinate e π i)) H (ultrascale_bounds_pair_reindex e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (pair_coordinate e π i)) ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' h_le_8010 h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs' h_le_8393 _ (siegel_uniformization_pair_1 e X hX π)
    obtain ⟨hp1, hp2⟩ := h_le_1628 π
    have height_ratio_le : 0 ≤ 2 * aggregate_weight variable_change_equiv sc.n (fun i => st (pair_coordinate e π i)) / (k * σ') := by positivity
    refine sq_le_of_add_error (MetricCone.matrix_norm_nonneg _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      profile_comparison sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c h_loc_19548 w sc g hR (J _) _ (siegel_uniformization_apply_1 X hX _)
  have hsplit := hB c h_loc_13642 w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' h_le_8010 h_loc_18522
    h_loc_7430 hΛ R hR1 h_le_389 s hs' h_le_8393 X hX
  have h_loc_20079 : (Fintype.card h_arg_11590 : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : h_arg_11590 => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with h_loc_14898
  have first_period_eq : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have h_loc_1846 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => h_loc_24056 π
  have h_loc_20571 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_loc_1846 h_loc_20571
  have h_loc_12097 : (∑ π, (stage_measure_bound sc.n (fun i => st (pair_coordinate e π i)) -
        2 * aggregate_weight variable_change_equiv sc.n (fun i => st (pair_coordinate e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, profile_comparison sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [stage_measure_bound_split e, aggregate_weight_eq_sum_pairs e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have h_loc_11725 : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have h_loc_7959 : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [h_loc_14898, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := h_loc_2990 α
      have h2 := hCS.pointwise_pos α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have h_le_4108 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul h_loc_11725 h_le_4108 (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have h_loc_10984 : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [h_loc_14898]; exact_mod_cast this
  have h_loc_24984 : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have h_loc_23692 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left h_loc_5995 h_loc_24984
      _ ≤ M * m := mul_le_mul_of_nonneg_right h_arg_1106 (by positivity)
  have h_le_8296 : 0 ≤ 2 * aggregate_weight e sc.n st / (k * σ') := by positivity
  have hS2 : stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have h_loc_23078 : (∑ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
        siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y (fun o i => X o (pair_coordinate e π i))) ^ 2 +
      ∑ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right h_arg_1106 (by positivity)
    have h2 : (Fintype.card h_arg_11590 : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right h_loc_20079 prime_bound_le
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have h_ne_zero_861 : (0 : ℝ) ≤ ∑ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
        siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y (fun o i => X o (pair_coordinate e π i))) ^ 2 +
      ∑ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y X) ≤
      √(∑ π, isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
        siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y (fun o i => X o (pair_coordinate e π i))) ^ 2 +
      ∑ i, isi_100 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [h_loc_14898]; ring
    rw [this]; exact hsplit
  have key := stage_parameter_error_bound hT prime_bound_le hδ1 hu0 hu1 first_period_eq h_loc_10984 h_loc_11725 hK1 h_loc_7959 (c := (c : ℝ)) (by exact_mod_cast hc0)
    (MetricCone.matrix_norm_nonneg _) h_ne_zero_861 hx' h_loc_23078 hS2
  have h_loc_16901 : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [h_loc_7233, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [h_loc_14898]; ring
  rw [h_loc_16901, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left h_loc_5995 h_loc_24984
  linarith


end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueAverages
