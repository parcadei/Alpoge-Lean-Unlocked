module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsUniformPairApproximationBound_M60352
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EquivariantBijectionTransfer_M27969
public import P.SiegelUniformizationFstOfProd_M63204
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.GaloisSmallParameterEstimate_M05841

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Pair

theorem exists_common_modulus_error_bound (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : NormalizedWeightCoordinates κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q₂ (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
    ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le (fun (p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) (D : NormalizedWeightCoordinates κ m → ZMod N₁) => (p.1, twist_equivariant_map p.2 D))
        (FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite
          (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
        (Inv_100.wei_100 fun α => (ζ α).toInv_100) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q _ hQ h_loc_21966 J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with h_arg_9053 | h_arg_9053
  · have h_loc_1940 : IsEmpty (EquivariantDomainMap 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [h_arg_9053] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_4227 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.theta_pow_le_scale (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have finite_prime_condition_of_max_valuation_diff : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [finite_prime_condition_of_max_valuation_diff, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have h_le_3913 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_19223 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := h_arg_9053
    have h_le_1469 : 0 < κ := by rw [hS.kappa_eq_ceil_inv_sq]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have tendsto_inv_pow_at_top_zero := h_mem_1343 (⟨e, he⟩, fun _ => 0) (⟨0, h_le_1469⟩, 0)
    have r1 := h_mem_1343 (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, h_le_1469⟩, 0)
    simp only [domain_weight_vector, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at tendsto_inv_pow_at_top_zero r1
    push_cast [Nat.cast_sub hN1] at tendsto_inv_pow_at_top_zero r1
    have hR : (N : ℝ) - 1 ≤ 2 * valuation_range := by
      rw [abs_le] at tendsto_inv_pow_at_top_zero r1; linarith [tendsto_inv_pow_at_top_zero.1, tendsto_inv_pow_at_top_zero.2, r1.1, r1.2]
    have h_loc_9917 : 0 ≤ valuation_range := le_trans (abs_nonneg _) tendsto_inv_pow_at_top_zero
    have h_le_5962 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have h_ne_zero_1243 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ pol_110 (by norm_num)
    have integral_base_eq : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ pol_110 (by norm_num)
    have h_loc_17465 : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) h_le_5962
    have h_le_7490 : valuation_range * 4 ≤ valuation_range * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.hundred_le_thirtieth_power]) h_loc_9917
    linarith [hQ i, sc.hundred_le_thirtieth_power]
  have h_le_7962 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_loc_21966 i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.hundred_le_thirtieth_power]) (1 / 1000 : ℝ); linarith)
  have h_loc_8855 : (0 : ℝ) < sc.T := by linarith
  have h_le_8244 : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) h_le_4227
  have h_ne_zero_1243 : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul h_loc_8855.le, ← Real.rpow_natCast]
    norm_num
  have polynomial_relation_iff : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_loc_8855.le]; norm_num
  have h1 : ∀ α : NormalizedWeightCoordinates κ m, Le (prime_power_residue_family_condition.residue_shift_2 (Q α.2) N₁) (J α).toEquivariantApproximation.toInv_100 (ζ α).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := floor_exp_bounds h_le_8244 hq (h_loc_21966 α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [polynomial_relation_iff]; exact hC) hB
    exact ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.invariant_pair_scale_comparison (fun _ _ => le_rfl) (J α) (J α) (by rw [h_ne_zero_1243]; exact hA) hB J₂ (hζ α)
      (h_loc_19223 α.2) (h_le_7962 α.2) hE.exists_small_power_specialization
  have h2 := ExtendedRiemannHypothesis_1.FiniteIndexData.weighted_product_estimate_1 h1
  have h_loc_19390 := padic_coefficient_condition_of_finite (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q) := Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100 with hF
  set f : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N → has_bounded_valuation_representation (κ := κ) Q := fun p => scale_valuation_representation 1 p.1 p.2 with hf
  let wrap : EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ZMod N₁) → NormalizedWeightCoordinates κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let h_loc_24896 : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ZMod N₁) → has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), twist_equivariant_map p.2 D)
  have h_loc_11732 : N₁ ≤ N := by
    have h_loc_24037 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_24037) hN₁
    exact_mod_cast this
  have h_bij_5 : ∀ D, Function.Bijective fun p => h_loc_24896 p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : twist_equivariant_map p.2 D = twist_equivariant_map q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [twist_equivariant_map, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [combine_residue_families_1] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [h_loc_24896, hx] at this
      exact add_right_cancel this
    · set x : EquivariantDomainMap 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with h_arg_1444
      have hsx : twist_equivariant_map x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, twist_equivariant_map, combine_residue_families_1]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [h_loc_24896]
  have hlo_102 : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) h_loc_11732
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (h_loc_24896 p D) = (fun α => prime_power_residue_family_condition.residue_shift_2 (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (hlo_102 (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, h_loc_24896, wrap, scale_valuation_representation, twist_equivariant_map, combine_residue_families_1, domain_weight_vector, prime_power_residue_family_condition.residue_shift_2, one_mul]
    push_cast
    linear_combination hk
  have h3 := ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteModelMeasure.equivariant_bijection_transfer h2 h_loc_19390 h_bij_5 hcomm
  let mul_vec_twisted_iterate : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ZMod N₁) → has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N := fun p D =>
    (p.1, twist_equivariant_map p.2 D)
  have hshift : ∀ D : NormalizedWeightCoordinates κ m → ZMod N₁, Function.Bijective fun x : EquivariantDomainMap 𝓔 N => twist_equivariant_map x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [twist_equivariant_map, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [combine_residue_families_1] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [twist_equivariant_map, combine_residue_families_1]
  have h_bij_2 : ∀ D, Function.Bijective fun p => mul_vec_twisted_iterate p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * N₁ / N with h_arg_5288
  have h_le_4907 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [h_arg_5288, div_le_one lie_103]
    calc (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (h_le_4227.trans h_le_3913)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
      mul_vec_twisted_iterate p.1 p.2 ≠ h_loc_24896 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) * Fintype.card (NormalizedWeightCoordinates κ m → ZMod N₁))) := by
    classical
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : NormalizedWeightCoordinates κ m, ((Finset.univ.filter fun q : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) * Fintype.card (NormalizedWeightCoordinates κ m → ZMod N₁)) / N := by
      intro α
      have h := translation_invariant_fiber_bound N N₁ (fun q : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ lie_103]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
        mul_vec_twisted_iterate p.1 p.2 ≠ h_loc_24896 p.1 p.2) ⊆ Finset.univ.biUnion fun α : NormalizedWeightCoordinates κ m =>
        Finset.univ.filter fun q : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [mul_vec_twisted_iterate, h_loc_24896, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
        mul_vec_twisted_iterate p.1 p.2 ≠ h_loc_24896 p.1 p.2).card : ℝ) ≤ ∑ α : NormalizedWeightCoordinates κ m,
        ((Finset.univ.filter fun q : (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_arg_5288]
    ring
  have h_le_1908 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans h_le_4227
  have coordinate_polynomial_5 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds hE.exists_small_power_specialization h_le_1908 (fun α => h_le_7962 α.2) J le_rfl
  have hM := ExtendedRiemannHypothesis_1.FiniteIndexData.analytic_matrix_bounds_map_1 h_loc_19390 coordinate_polynomial_5
  have h4 := ExtendedRiemannHypothesis_1.FiniteIndexData.filtered_pair_density_bound h3 h_bij_2 h_le_4907 hτ1 (by convert hτ) hM
  have h5 := ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteModelMeasure.invariant_family_comparison_zero (w := w) (Δ := NormalizedWeightCoordinates κ m → ZMod N₁) h_bij_2 1
    (Prod.fst : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N → has_bounded_valuation_representation (κ := κ) Q) (fun _ _ => rfl)
  have abv_100 := ExtendedRiemannHypothesis_1.FiniteIndexData.lintegral_le_of_exceptional_set h4 h5
  have hn1 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.add (FiniteIndexData.exi_108 f h_loc_19390 F) (FiniteIndexData.square_corner_bounds_map 1 Prod.fst FiniteIndexData.exists_bounded_local_ideal_expansion))
      (FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exi_108 f h_loc_19390 F)) 0 := by
    intro X _
    simp [FiniteIndexData.add, Inv_100.combine_siegel_families, FiniteIndexData.square_corner_bounds_map, FiniteIndexData.exists_bounded_local_ideal_expansion, zero_box_add_1]
  have hn2 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.add (Inv_100.wei_100 fun α => (ζ α).toInv_100) FiniteIndexData.exists_bounded_local_ideal_expansion) (Inv_100.wei_100 fun α => (ζ α).toInv_100) 0 := by
    intro X _
    simp [FiniteIndexData.add, Inv_100.combine_siegel_families, FiniteIndexData.exists_bounded_local_ideal_expansion, box_zero_eq_top]
  have h7 := ExtendedRiemannHypothesis_1.FiniteIndexData.le_of_square_corner_bounds (ExtendedRiemannHypothesis_1.FiniteIndexData.action_bound_of_square_error abv_100 hn1) hn2
  refine ⟨h7.1, fun A X h_le_5470 => (h7.2 A X h_le_5470).trans ?_⟩
  have he1 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hsum : √(∑ _α : NormalizedWeightCoordinates κ m, prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √(Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_3371 : τ ≤ sc.T ^ (-9 : ℝ) := by
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_le_5132 : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add adj_101]; norm_num
    rw [h_arg_5288, div_le_iff₀ lie_103]
    have h_ne_zero_1081 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg adj_101.le _
    calc (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (h_le_1908.trans hu) h_ne_zero_1081
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, h_le_5132]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => h_le_7962 α.2
      _ = (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_le_1908 (Real.rpow_nonneg adj_101.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := galois_small_parameter_estimate hE.exists_small_power_specialization h_le_1908 h_le_4907 h_loc_3371 hS
  rw [hsum]
  linarith

end ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure
