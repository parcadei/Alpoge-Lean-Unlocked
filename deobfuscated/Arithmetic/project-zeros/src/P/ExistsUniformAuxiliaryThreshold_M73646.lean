module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.ScaleEstimateOfCardAndLogBounds_M88786

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueFiberMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem measure_exists_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  unfold thi_100
  have e : {o : characteristic_locus | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem card_split_fiber_le (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem uniform_carry_measure_le {N N₁ : ℕ} [NeZero N] {ξ : characteristic_locus → ZMod N} (hξ : siegel_uniformization_1 ξ) :
    thi_100 (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [uniform_event_pullback_eq hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast card_split_fiber_le N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem sixteen_le_rpow {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le pol_110 ha

theorem index_product_le_rpow {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (theta_pow_le_scale_1 : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_3391 : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact theta_pow_le_scale_1) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) h_le_3767
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem exists_uniform_auxiliary_threshold {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * int_to_lex_product τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_lt_382 : 16 ≤ T ^ (1 / 4 : ℝ) := sixteen_le_rpow hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (sixteen_le_rpow hT (by norm_num))
  clear hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add adj_101]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul adj_101.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one adj_101.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have abv_100 : int_to_lex_product τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold int_to_lex_product
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have finite_prime_condition_of_max_valuation_diff : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), finite_prime_condition_of_max_valuation_diff, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul adj_101.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add adj_101]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h_lt_382 (by positivity)
  have h_loc_9582 : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add adj_101]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem equivariant_residue_shift {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : EquivariantDomainMap 𝓔 N) (d : NormalizedWeightCoordinates κ m → ZMod N₁) (b : has_bounded_valuation_representation (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    scale_valuation_representation 1 b (twist_equivariant_map x d) = combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have wed_100 : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, wed_100, Nat.mod_eq_of_lt (by omega)]
  simp only [scale_valuation_representation, twist_equivariant_map, combine_residue_families_1, domain_weight_vector, hsum]
  push_cast
  ring

theorem exists_common_modulus_shift_bounds (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁)) (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q),
      siegel_uniformization_1 (fun o => (X₀ o, D o, B' o)) →
      dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (twist_equivariant_map (X₀ o) (D o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
        ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 _ valuation_range _ _ Q _ _ h_loc_21966 J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hc : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by simp [NormalizedWeightCoordinates]
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact index_product_le_rpow hS.hundred_le_theta hS.kappa_le_theta hS.index_le_radius hS.r_le hS.theta_pow_le_scale
  have exc_101 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) with h_loc_17124
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h_loc_21966 α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add adj_101]; norm_num
    have h_le_1120 : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * ((N₁ : ℝ) / N) with h_arg_5288
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h_loc_19293 : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ lie_103, inv_mul_eq_div, le_div_iff₀ (pow_pos adj_101 10)]
    exact hN₁
  have h_le_4907 : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have field_condition_of_matrix_valuation : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg adj_101.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard h_loc_19293 (by positivity) exc_101
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := field_condition_of_matrix_valuation
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos adj_101 2) (pow_le_pow_right₀ pol_110 (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  have orbit_height := prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds hT hcard (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2)
    (fun α => by linarith [h_loc_21966 α.2]) J (S := S) le_rfl
  have hξ : ∀ α : NormalizedWeightCoordinates κ m, siegel_uniformization_1 (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ hU
    have h2 := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h1
    have h3 := FiniteIndexData.uniformization_comp_1
      (FiniteIndexData.uniform_fibers_of_equiv (Equiv.piSplitAt α fun _ : NormalizedWeightCoordinates κ m => ZMod N)) _ h2
    exact FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ h3
  have h_inj_9 : Function.Injective fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) × has_bounded_valuation_representation (κ := κ) Q =>
      (p.1, p.2.1, scale_valuation_representation 1 p.2.2 (twist_equivariant_map p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [scale_valuation_representation] using congrFun h3 α
    rw [hb]
  have h_inj_109 : Function.Injective fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) × has_bounded_valuation_representation (κ := κ) Q =>
      (p.1, p.2.1, combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [combine_residue_families_1, scale_valuation_representation] using congrFun h3 α
    rw [hb]
  have dedekind_valuation : siegel_uniformization_1 (fun o => scale_valuation_representation 1 (B' o) (twist_equivariant_map (X₀ o) (D o))) := by
    have h1 := FiniteIndexData.uniformization_comp_1
      (precomp_bijective_preserves_fiber_condition (Finite.injective_iff_bijective.mp h_inj_9)) _ hU
    have h2 := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h1
    exact FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h2
  have double_le_scaled_pow : siegel_uniformization_1 (fun o =>
      combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := FiniteIndexData.uniformization_comp_1
      (precomp_bijective_preserves_fiber_condition (Finite.injective_iff_bijective.mp h_inj_109)) _ hU
    have h2 := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h1
    exact FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ h2
  have himp : ∀ o, scale_valuation_representation 1 (B' o) (twist_equivariant_map (X₀ o) (D o)) ≠
      combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o) →
      ∃ α : NormalizedWeightCoordinates κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (equivariant_residue_shift (X₀ o) (D o) (B' o) hc)
  have hpr : thi_100 (fun o => scale_valuation_representation 1 (B' o) (twist_equivariant_map (X₀ o) (D o)) ≠
      combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ thi_100 (fun o => ∃ α : NormalizedWeightCoordinates κ m, N ≤ ((X₀ o).2 α).val + N₁) := locus_measure_mono himp
      _ ≤ ∑ α : NormalizedWeightCoordinates κ m, thi_100 (fun o => N ≤ ((X₀ o).2 α).val + N₁) := measure_exists_le_sum _
      _ ≤ ∑ _α : NormalizedWeightCoordinates κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => uniform_carry_measure_le (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := orbit_height _ _ dedekind_valuation double_le_scaled_pow τ h_le_4907 hτ1 hpr
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (exists_uniform_auxiliary_threshold hT.1 hcard h_le_4907 hτ2 hS0 hST)

end ExtendedRiemannHypothesis_1.Filter.ResidueFiberMeasure
