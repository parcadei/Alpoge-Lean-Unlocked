module

public import P.ApproximationExponentLeInvPow_M27847
public import P.FinitePolynomialSystemEstimate_M66763
public import P.EquivariantPrimeFamilyBound_M76414
public import P.UltrafilterCoordinateApproximation_M26885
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

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

private theorem ultrafilter_model_coefficient_condition (w : FlatUltrafilterModel) : masked_coefficient_condition_1 w.A :=
  fun ℓ _ _ hx hx' => dist_eq_coordinate_dist w.exact ℓ hx hx'

private def prod_fun_equiv {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def thr_101 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem threshold_joint_observable (Ω : σ → ℕ) (P : ℕ) {E : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : siegel_uniformization_1 E) : joint_observable_condition fun α ω => thr_101 Ω P α (E ω) := by
  have h1 : siegel_uniformization_1 fun ω α => ((E ω).1 α, (E ω).2 α) := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (prod_fun_equiv _ _)
  have h2 : joint_observable_condition fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((joint_iff_marginals_and_independence (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact characteristic_family_postcomp h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem threshold_iterate_bound (A : DenseRationalPlaceSystem) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    EquivariantFiltrationAssignment (fun E : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => thr_101 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => thr_101 Ω P α (E ω) := fun α => hE.1.comp (thr_101 Ω P α)
    unfold exists_iterate_close_to_constant
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_local_observable g (hL α)]
    rfl
  · exact mem_polar_cone_of_eq_zero A.prod (projection_component_eq_zero (fun α => hE.1.comp (thr_101 Ω P α)) s)

private theorem threshold_iterate_comparison (A : DenseRationalPlaceSystem) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : siegel_uniformization_1 E) :
    satisfies_masked_bounds A (exists_iterate_close_to_constant A.toNormalizedMeasureAction (fun α ω => thr_101 Ω P α (E ω)) s) :=
  FiniteFamilies_7.iterate_satisfies_mask _ (threshold_joint_observable Ω P hE) s

private theorem sum_character_reindex (w : FlatUltrafilterModel) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z k) (u k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar int_109 (x := u) fun k => ⟨mem_polar_cone_of_eq_zero w.A.prod (hu k).1, (hu k).2⟩
  exact sum_character_prod_univ_right hK u hmem

theorem log_bound_of_galois_field_measure (h : galois_field_measure_condition) : galois_measure_condition_2 := by
  obtain ⟨c₀, h_le_822⟩ := galois_ball_scale_estimate h (finite_polynomial_system_estimate h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g h_loc_2028 σ _ _ h_loc_23734 S h_finite_53 hi h_arg_7052 q _ z hq hqz h_loc_16434 J R D ε h_loc_21504 hR1 h_loc_22470 h_le_4780 hε0 congruent_one_pow Ω h_loc_5753 h_le_8036 h_loc_12415
    Ps h_arg_14544 s valuation_weight_1 hs h_mem_1607 h_loc_15991 N h_loc_17465 h_loc_5238 v _ h_loc_12225 X Rx hU ν hνs h_loc_21403
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_le_3098 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_le_6305 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ pol_110
  have h_loc_22088 : sc.T ^ max c₀ 12 ≤ g.β := h_loc_2028.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans h_le_6305 h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_le_6305 h_loc_17465
  have h_loc_1546 : 1 ≤ N := by exact_mod_cast hN1
  have h_loc_9117 : FiniteMeasureScaleBounds c₀ sc g := FiniteMeasureScaleBounds.mono hc0 h_loc_2028
  have h_loc_1420 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ pol_110 hc0
  have h_loc_16438 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_loc_8098 hc0
  have tan_101 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_loc_16438 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have h_le_7696 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans h_loc_1420 (h_le_8036 α)
  have h_loc_24535 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_loc_1420 (Nat.cast_nonneg _)) (h_loc_12415 α)
  have h_le_2532 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 pol_110
  have h_mem_1191 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_loc_22210 sc.cubic_splitting_bound
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have coefficient_norm_4 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_mem_1191)]
    exact h_mem_1191
  have h_le_2921 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le h_le_2532 coefficient_norm_4
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := uniform_pair_approximation.nonneg_of_invariant_approximation w h_loc_21504
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold FlatUltrafilterModel.invariant_approximation_element
        rw [Finset.univ_eq_empty, sum_empty_eq_zero]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.local_divisor_weight ν 0 = 0 := by
        unfold SubspaceDegree.local_divisor_weight
        rw [SubspaceDegree.degree_zero_1, Finset.sum_eq_zero fun ℓ _ => by rw [Place_1.eq_zero_of_derivation_relation, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have val_151 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have h_loc_8439 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg tangent_size_one_of_height_axioms) (hqz α)
  have h_le_461 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_17465
  set sM : Nat.Primes → ℝ := fun P => min (valuation_weight_1 P) (g.β * sc.T) with h_arg_4635
  have h_le_6992 : ∀ P, 0 ≤ sM P := fun P => le_min (h_loc_15991 P) (by positivity)
  have h_le_2743 : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have h_le_1364 : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (h_mem_1607 α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let four_to_nine_index : (characteristic_locus → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.invariant_approximation_element J fun α ω => E ω α
  let tt : Nat.Primes → (characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α ω => thr_101 Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have hlo_102 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (characteristic_locus → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, siegel_uniformization_1 G → (r G).mul_volume_ball_le_lintegral_of_circle_average = 0) ∧ (P ∈ Ps → ∀ (E : characteristic_locus → ∀ α, ZMod (q α))
        (E' : characteristic_locus → ∀ α, Fin (v α)) (G : characteristic_locus → Θ), siegel_uniformization_1 (exi_114 (exi_114 E E') G) →
        γ P ≤ (w.A.pl P).b (four_to_nine_index E) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (tt P (exi_114 E E') ⊞₂ r G)) ∧
        isi_100 (tt P (exi_114 E E') ⊞₂ r G) ≤ ϱ P ∧ isi_100 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, ist_101, ite_101, r, hr, hr0, hm⟩ := h_le_822 w sc g h_loc_9117 σ h_loc_23734 S h_finite_53 hi h_arg_7052 q z tan_101 hqz h_loc_16434 J Ω h_loc_5753
        h_le_7696 h_loc_24535 P (h_arg_14544 P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_le_1364 α P) (h_le_6992 P)
        (h_le_2743 P) v h_loc_12225
      exact ⟨Θ, ist_101, ite_101, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, ist_101, ite_101, r, hr, hr0, -⟩ := h_le_822 w sc g h_loc_9117 σ h_loc_23734 S h_finite_53 hi h_arg_7052 q z tan_101 hqz h_loc_16434 J Ω h_loc_5753
        h_le_7696 h_loc_24535 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_le_1364 α P)
        (h_le_6992 P) (h_le_2743 P) v h_loc_12225
      exact ⟨Θ, ist_101, ite_101, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ h_loc_19442 iN r hr hr0 hm using hlo_102
  let _ : ∀ P, Fintype (Θ P) := h_loc_19442
  have _ : ∀ P, Nonempty (Θ P) := iN
  let sequence_index_bound : Fin N → characteristic_locus → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_loc_7291 : Fin N → characteristic_locus → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let lie_adjoint_matrix : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : siegel_uniformization_1 fun ω i => (sequence_index_bound i ω, h_loc_7291 i ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU lie_adjoint_matrix
  have h_loc_10156 := (joint_iff_marginals_and_independence (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have h_loc_3096 : ∀ k, siegel_uniformization_1 (X k) := fun k => ((uniform_pair_iff (E := X k) (E' := Rx k)).1 (h_loc_10156.1 k)).1
  have h_loc_6260 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun i => tt P (exi_114 (sequence_index_bound i) (h_loc_7291 i))) := by
    intro P hP
    rw [h_loc_21403 P hP]
    congr 1
    refine sum_character_reindex w h_loc_10156.2 _ fun k => ⟨?_, ?_⟩
    · exact ((valuation_condition_of_local_1 (A := w.A) ((h_loc_10156.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).projection_eq_zero_of_galois
    · refine (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc ((h_loc_10156.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_loc_9239 : w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X = prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i) := by
    refine sum_character_reindex w h_loc_10156.2 _ fun k => ⟨(J k.1).mean (X k) (h_loc_3096 k), ?_⟩
    exact ((J k.1).fix (X k) (h_loc_3096 k)).mono fun ω ω' e => congrArg Prod.fst e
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
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ pol_110
    nlinarith
  obtain ⟨y, hy1, hy2, h_loc_18248⟩ := equivariant_prime_family_bound w (ultrafilter_model_coefficient_condition w) Θ Ps four_to_nine_index h_loc_23063 h_ne_zero_772 (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => h_loc_21504 (fun α ω => E ω α) hE)
    (fun E hE => ultrafilter_coordinate_approximation w sc J (fun α ω => E ω α) hE) tt (fun P => threshold_iterate_bound w.A Ω P _)
    (fun P E hE => threshold_iterate_comparison w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) h_loc_1546 sequence_index_bound h_loc_7291 hUs ν hνs h_loc_6260
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := extension_set_product_bound (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 h_loc_22210 h_mem_1191 val_151 hε0 rfl
  have h_loc_4964 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_le_2532 h_le_3098
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_le_2921 h_le_3098
  have h_le_7371 : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α P) P - g.β / sc.T -
      100 * ε * valuation_weight_1 P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have exh_100 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := large_scale_perturbation_bound (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (valuation_weight_1 := valuation_weight_1 P) (δ := 1 / (N * sc.T ^ 5)) h_loc_22210 val_151 h_loc_23734 h_loc_8439 h_loc_16434 hε0 congruent_one_pow h_le_461 h_loc_5238
      (by positivity) le_rfl (h_loc_15991 P) rfl
    have e1 : ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α P) P - g.β / sc.T - 100 * ε * valuation_weight_1 P * Real.sqrt z) =
        ∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * valuation_weight_1 P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have spe_100 : ϱ P = 10 * min (valuation_weight_1 P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, spe_100]
    have combine_arithmetic_bounds : (N : ℝ) * (∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * valuation_weight_1 P * Real.sqrt z)) ≤ N * (∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (valuation_weight_1 P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (valuation_weight_1 P) (g.β * sc.T) * √(k * z)) := by
      have finite_prime_condition_of_max_valuation_diff : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have integral_polynomial_hypothesis_of_aux_conditions : (N : ℝ) * k * (g.β / sc.T + 100 * ε * valuation_weight_1 P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * valuation_weight_1 P * √z)) := by ring
      have eval_zero_combination_eq_sq : (N : ℝ) * (ε * √k) * (10 * min (valuation_weight_1 P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (valuation_weight_1 P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * valuation_weight_1 P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).local_exponent_sum_sub_correction (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * valuation_weight_1 P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left combine_arithmetic_bounds exh_100
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans h_loc_4964) (by linarith), ?_, ?_⟩
  · rw [h_loc_9239]
    exact hy2.trans number_field_polynomial_data_2
  · linarith

end com_125
