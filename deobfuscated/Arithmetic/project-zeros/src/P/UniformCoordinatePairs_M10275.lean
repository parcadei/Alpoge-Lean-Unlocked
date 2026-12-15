module
public import P.PrimeUltrascaleBounds_M93821
public import P.LocalColorModulusComparison_M40927
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.SiegelUniformizationUnitShear_M44414
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.EndpointModulusEstimate_M44694

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ExponentialMoments

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

private theorem uniform_coordinate_pairs {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : characteristic_locus → ∀ α, Γ α} {X : characteristic_locus → ∀ α, Δ α} (h : siegel_uniformization_1 (exi_114 A X)) :
    (∀ α, siegel_uniformization_1 fun o => (A o α, X o α)) ∧ joint_observable_condition fun α o => (A o α, X o α) := by
  have hu : siegel_uniformization_1 (fun o (α : σ) => (A o α, X o α)) :=
    siegel_uniformization_1.comp h (f := fun p α => (p.1 α, p.2 α))
      (uniform_fibers_of_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact joint_iff_marginals_and_independence.1 hu

theorem exists_galois_measure_threshold (hS : galois_field_measure_condition) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : RationalUltrascale) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.InvariantPairApproximation sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → FiniteMeasureScaleBounds c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      multiplicity_scale_condition e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (D : characteristic_locus → Box Q₂), siegel_uniformization_1 (fun o => (B' o, Z o, D o)) →
      dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
        ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).Y
            (fun o => combine_residue_families_1 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR h_mem_949 Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ h_loc_20140 weight_difference_bound B' Z D hU
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have exc_101 : 0 ≤ t := by positivity
  have h_le_6305 : 1 ≤ sc.T ^ c := one_le_pow₀ pol_110
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := inv_le_one_of_one_le₀ h_le_6305
  obtain ⟨hB', h_loc_1763, h_arg_14487⟩ := (uniform_pair_iff (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨int_109, hD, h_arg_3363⟩ := (uniform_pair_iff (E := Z) (E' := D)).1 h_loc_1763
  have hind : Indep (exi_114 B' Z) D := (Indep.indep_pair_reassoc h_arg_14487 h_arg_3363).1
  have h_mem_481 : siegel_uniformization_1 (exi_114 B' Z) := uniform_pair_iff.2 ⟨hB', int_109,
    h_arg_14487.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : characteristic_locus → Box Q := fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) with hX₁
  set D' : characteristic_locus → Box Q₂ := fun o => e.finite_polynomial_system_estimate u (D o) with hD'
  set X₂ : characteristic_locus → Box Q₂ := fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have h_loc_13590 : siegel_uniformization_1 X₁ := siegel_uniformization_1.comp (siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec) (e.prime_system_estimate u)
  have h_loc_23085 : siegel_uniformization_1 D' := siegel_uniformization_1.comp hD (e.prime_system_estimate u)
  have h_loc_23351 : observable_relation X₁ (exi_114 B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) = e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o') (Z o'))
    rw [h1, h2]
  have h_finite_115 : observable_relation D' D := fun o o' h => by
    show e.finite_polynomial_system_estimate u (D o) = e.finite_polynomial_system_estimate u (D o')
    rw [h]
  have h_finite_24 : observable_relation D D' := fun o o' h => (e.finite_polynomial_system_estimate u).injective h
  have h_loc_5771 : Indep X₁ D' := hind.mono h_loc_23351 h_finite_115
  have hDX : siegel_uniformization_1 (exi_114 D' X₁) := uniform_pair_iff.2 ⟨h_loc_23085, h_loc_13590, h_loc_5771.symm⟩
  obtain ⟨hcu, hci⟩ := uniform_coordinate_pairs hDX
  have h_loc_25001 := (joint_iff_marginals_and_independence (E := fun α o => D' o α)).1 h_loc_23085
  have h_loc_22 := (joint_iff_marginals_and_independence (E := fun α o => X₁ o α)).1 h_loc_13590
  have h_loc_6939 : siegel_uniformization_1 (exi_114 D (exi_114 B' Z)) := uniform_pair_iff.2 ⟨hD, h_mem_481, hind.symm⟩
  have h_loc_9831 : siegel_uniformization_1 (exi_114 (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨h_le_8646, -, hi⟩ := uniform_pair_iff.1
      (siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_6939 (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact uniform_pair_iff.2 ⟨h_le_8646, int_109, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_loc_21759 : siegel_uniformization_1 X₂ := siegel_uniformization_1.comp (siegel_uniformization_1.comp h_loc_9831 combine_residue_coordinates_spec) (e.prime_system_estimate u)
  have h_loc_21311 := (joint_iff_marginals_and_independence (E := fun α o => X₂ o α)).1 h_loc_21759
  have hT₂ : sc.T ≤ sc₂.T := hT
  have h_ne_zero_680 : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have h_le_1478 : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : RationalUltrascale :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, exists_computable_growth_exponent := sc₂.exists_computable_growth_exponent, one_le_parameter := sc₂.one_le_parameter,
      log_bound_eq := le_min (by rw [hn, hY]; linarith [sc.log_bound_eq]) sc₂.log_bound_eq,
      hundred_le_thirtieth_power := h_ne_zero_680, cubic_splitting_bound := h_le_1478.trans sc₂.cubic_splitting_bound, ramification_index_pos := sc₂.ramification_index_pos,
      linear_count_le_log_cube := sc₂.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by linarith) h_le_1478),
      tau_pos := sc₂.tau_pos,
      tau_eq_1 := sc₂.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc₂.ramification_index_pos.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.ramification_index_pos.le (by linarith) h_le_1478) 4),
      bound_trans_eq := sc₂.bound_trans_eq }
  let h_loc_20765 : ∀ α, w.InvariantPairApproximation sc₃ (Q₂ α) (st α) := fun α =>
    { toEquivariantApproximation := (J₂ α).toEquivariantApproximation, concatenate_intervals := (J₂ α).concatenate_intervals, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, measure_eq_1 := le_min (h_loc_20140 α) (J₂ α).measure_eq_1 }
  have h_loc_9253 : sc₃.τ = sc.τ := hτ
  have h_le_2088 : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.ramification_index_pos.le adj_101.le) (h2.trans he1) (by norm_num)
    linarith [sc.tau_eq_1]
  have hres : ∀ α, ∃ J' : w.InvariantPairApproximation sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    com_125.FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose finite_index_family_1 h_le_547 using hres
  set W : ∀ α, characteristic_locus → ZMod (Q₂ α) := fun α => valuation_of_directional_difference (fun o => D' o α) (exists_uniform_adjoint_residual_bound fun o => X₁ o α) with hW
  have h_le_4685 : ∀ α, siegel_uniformization_1 (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (exists_uniform_adjoint_residual_bound fun o => X₁ o α) :=
      ((uniform_pair_iff (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [exists_uniform_adjoint_residual_bound, h])
    exact Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.uniformization_of_indep (h_loc_25001.1 α) hi
  have hA : ∀ α, dist ((h_loc_20765 α).Y (W α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => D' o α))
      ((finite_index_family_1 α).Y (fun o => X₁ o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * exists_uniform_approximation_exponent (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((uniform_pair_iff (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (exists_uniform_adjoint_residual_bound fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [exists_uniform_adjoint_residual_bound, h])
    have h_ne_zero_368 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_loc_5132 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log h_loc_5132).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((h_loc_20765 α).measure_eq_1)
    have h_loc_6163 : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_loc_22210 (le_self_pow₀ pol_110 (by omega)))).trans
          (by norm_num)
      rw [h_loc_9253]; linarith
    refine ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.PrimePowerMeasure_1.local_color_modulus_comparison w (h_loc_20765 α) (finite_index_family_1 α) (c := fun o => D' o α)
      (h_loc_25001.1 α).1 hcard (h_loc_22.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (h_le_4685 α) h_loc_6163 ?_
    have h_loc_1740 := measure_lift_add_error_le (X := fun o => D' o α) (V := exists_uniform_adjoint_residual_bound fun o => X₁ o α) (h_loc_25001.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [exists_uniform_adjoint_residual_bound]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ h_loc_5132, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact h_loc_1740.trans hle
  have h_le_1699 : 1 ≤ g.β := h_le_6305.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_loc_4613.hundred_le_Q α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have h_loc_10854 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := h_loc_4613.mul_weight_bound π
    have h_mem_2083 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_ne_zero_173 : 0 ≤ H := by linarith [h_loc_4613.one_le_height_3]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) h_mem_2083 (by positivity) (mul_nonneg h_ne_zero_173 hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have h_le_3820 : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_loc_22210 (le_self_pow₀ pol_110 (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((h_loc_20765 α).Y (W α)) ((h_loc_20765 α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * exists_uniform_approximation_exponent (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    com_125.FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w (h_loc_20765 α) (h_loc_20765 α) (h_le_4685 α) (h_loc_21311.1 α) h_le_3820
      (ExtendedRiemannHypothesis_1.CyclicMeasure.endpoint_modulus_estimate_1 e u exc_101 hN' hQ' h_loc_10854 hU α)
  have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction D = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => D' o α := by
    rw [com_125.ResidueIntegration_2.valuation_matrix_congr h_finite_24 h_finite_115]
    exact (sum_character_eq_joint_condition w.A h_loc_25001.2 fun α => (h_loc_25001.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => D' o α with hf
  have hgoal : dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
      ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).Y
          (fun o => combine_residue_families_1 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) =
      dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set h_loc_24608 : ∀ α, characteristic_locus → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with h_loc_3096
  have hmem : ∀ α, x α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧ y α ∈ parameter_fiber_set w.A (h_loc_24608 α) ∧
      f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (h_loc_22.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (h_loc_22.1 α)⟩,
      ⟨((J₂ α).fix _ (h_le_4685 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_le_4685 α)⟩,
      ⟨(bounded_parameter_set_of_loc (h_loc_25001.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
    · simpa using Inv_100.projection_coloring_eq_zero (w := w) (1 : ℝ≥0) _ (h_loc_25001.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ parameter_fiber_set w.A (h_loc_24608 α) := fun α =>
    ⟨Ari_102.PrimeLocalAnalysis.ModularMeasure_3.exists_uniform_witt_bound_1 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Mri_100.filtration_sum_projection, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (dist_character_sum_le_1 w.A hci hxf hyf).1
  rw [← (dist_character_sum_le_1 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (dist_character_sum_le_1 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * exists_uniform_approximation_exponent (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * exists_uniform_approximation_exponent (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have h_le_2550 : 0 ≤ b₁ := by
    have := sc₂.ramification_index_pos
    have : 0 ≤ exists_uniform_approximation_exponent (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * exists_uniform_approximation_exponent (t + sc₃.τ) sc₃.T
    positivity
  have exists_normalized_moment_derivative : dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [h_le_547 α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have has_deriv_at_linear_mul_difference : dist (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) ≤
      M * b₂ := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_11725 : M ≤ sc.T := by
    have h1 := h_loc_4613.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ adj_101.le hT₂ c'))
  have hnum := ExtendedRiemannHypothesis_1.CyclicMeasure.small_error_scale_estimate_1 (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' h_loc_22210
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) h_loc_11725
    sc₂.ramification_index_pos.le he₂ sc.tau_pos.le h_le_2088
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * exists_uniform_approximation_exponent ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * exists_uniform_approximation_exponent (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, h_loc_9253]
  calc dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f)
      ≤ dist (prime_power_fiber_scaling_finset_sum Finset.univ x ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) +
        dist (prime_power_fiber_scaling_finset_sum Finset.univ y ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) (prime_power_fiber_scaling_finset_sum Finset.univ z ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end ExtendedRiemannHypothesis_1.BlockNormalForm.ExponentialMoments
