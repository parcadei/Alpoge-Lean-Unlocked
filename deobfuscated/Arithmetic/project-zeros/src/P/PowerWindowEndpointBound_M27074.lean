module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.PairCoordinateInjective_M82874
public import P.IntervalIndexUnique_M77446
public import P.UniformizationReindex_M81307
public import P.SiegelUniformizationCoord_M23720
public import P.PrimeIntervalExponentialBound_M70164
public import P.UnitDetResidueTransform_M51909
public import P.NonnegOfInvariantApproximation_M63565
public import P.UniformizationCoord_M01095
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.UniformOfDisjointCoordinates_M30327

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

private theorem binary_endpoint_weight_bound (w : com_125.FlatUltrafilterModel) (e : endpoint_order_condition Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, nonnegative_function_family_bound n (st α)) (hs : nonnegative_function_family_bound n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) {Γ : Type} (V : characteristic_locus → Γ) (hV : Loc V) :
    matrix_family_bilinear_form (w.con_100 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
             w.con_100 P n (st (e.lo ())) (E (e.lo ()))) (witt_lift_matrix_condition (w.A.res P) V) ≤
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n s (E α)) (witt_lift_matrix_condition (w.A.res P) V) := by
  have eva_108 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [com_125.FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
    rw [← Ari_102.PrimeLocalAnalysis.Core.map_pair_add, ← com_125.Core.map_finset_sum_2, ← Ari_102.PrimeLocalAnalysis.Core.map_valuation_matrix_of_loc (w.core P) hV,
      ((w.core P).preserves_pairing_and_invariant _ _).1, ((w.core P).preserves_pairing_and_invariant _ _).1]
    have key := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.unit_det_residue_transform (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ eva_108]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt]
    rw [huniv, Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.sum_pair_eq_binary_sum eva_108]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at eva_108 ⊢
      generalize e.lo () = b at eva_108 ⊢
      fin_cases a <;> fin_cases b <;> simp at eva_108 ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at eva_108 ⊢
      generalize e.lo () = b at eva_108 ⊢
      fin_cases a <;> fin_cases b <;> simp at eva_108 ⊢
  · simp only [com_125.FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
    rw [huniv, Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.sum_pair_eq_binary_sum eva_108]

private theorem finite_ball_profile_nonnegative (g : FiniteSetWithZeroAndFinset) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    nonnegative_function_family_bound n (PrimeMeasure_12.finite_ball_profile_1 g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold PrimeMeasure_12.finite_ball_profile_1 com_125.bal_100
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold PrimeMeasure_12.finite_ball_profile_1 com_125.bal_100
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold PrimeMeasure_12.finite_ball_profile_1 com_125.bal_100
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold PrimeMeasure_12.finite_ball_profile_1    com_125.bal_100
    simp [hjm]

private theorem ultrascale_weight_le {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Pl h_arg_11590 σ : Type} [Fintype σ]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ PrimeMeasure_12.finite_ball_profile_1 g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.concatenate_intervals α).2.2.2 j (by omega)]; rfl)
  unfold PrimeMeasure_12.finite_ball_profile_1 com_125.bal_100
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.tendsto_centered_value_log i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem power_window_endpoint_bound (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : endpoint_order_condition Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
        matrix_family_bilinear_form ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨submodule_size_bound, hK⟩ := PrimeMeasure_12.exists_scale_exponent hS (c₁ + 1)
  obtain ⟨nat_matrix_to_real, h_loc_9872⟩ := PrimeBlockMeasure.residue_error_measure_bound (c₁ + 4)
  refine ⟨max submodule_size_bound nat_matrix_to_real, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z h_mem_481
  have h_le_8713 : submodule_size_bound ≤ c := le_trans (le_max_left _ _) hc
  have hcR : nat_matrix_to_real ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have hV : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) :=
    FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := Q) (N := N)) _ h_mem_481
  have weight_difference_bound : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.mul_weight_bound ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ adj_101.le (by nlinarith) c
    have h_ne_zero_173 : 0 ≤ H := le_trans zero_le_one hC.one_le_height_3
    have h_ne_zero_368 : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_ne_zero_173) h_ne_zero_368
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, h_loc_21951⟩ := h_loc_9872 c hcR e J hC.one_le_height_3 hu weight_difference_bound hR.1.1 _ hV
  have hB' : siegel_uniformization_1 B' := (uniform_pair_iff.1 h_mem_481).1
  have h_loc_6445 : ∀ P : Nat.Primes, isi_100 (witt_lift_matrix_condition (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : Ari_102.PrimeLocalAnalysis.H B' ≤ sc.T ^ 2 := by
      rw [entropy_uniform hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := local_value_sq_eq (W := w.A.res P) hB'.1
    nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition (w.A.res P) B')]
  refine (hK c h_le_8713 w sc g hR hG m l L q₀ N Q hC.prime hC.prime_le_scale hC.weight_sequence_bounds hC.exp_ceil_log_le hC.depth hC.eight_le_level
    hC.hundred_le_Q hC.pointwise_pos hC.measure_family hcard B' Z h_mem_481 _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine com_125.indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_loc_21951 ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := binary_endpoint_weight_bound w e P sc.n st (PrimeMeasure_12.finite_ball_profile_1 g m l L) (fun α => (J α).concatenate_intervals)
        (finite_ball_profile_nonnegative g hC.depth l L) (ultrascale_weight_le hC) u E hE B' hB'.1
      set F := witt_lift_matrix_condition (w.A.res P) B'
      set y := w.con_100 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y fun o => combine_residue_families_1 (B' o) (Z o))
      have hlip : matrix_family_bilinear_form x F ≤ matrix_family_bilinear_form y F + isi_100 F * dist x y := by
        have h := pairing_sub_profile_bound F x y
        rw [matrix_family_pairing_comm F x, matrix_family_pairing_comm F y] at h
        linarith [(abs_le.1 h).2]
      have height_bound_prod : isi_100 F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (h_loc_6445 P) hd dist_nonneg adj_101.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have polynomial_relation_iff : 1 ≤ sc.T ^ 2 := one_le_pow₀ pol_110
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ polynomial_relation_iff) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ adj_101]; linarith
    nlinarith [inv_pos.2 hA]

theorem exists_uniform_galois_scale_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
        matrix_family_bilinear_form ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := power_window_endpoint_bound hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_mem_481
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_le_4032 : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  rw [ExtendedRiemannHypothesis_1.ResidueCountLowerBound.invariant_family_residue_bound e _ u B' Z h_mem_481]
  have hP : ∀ π : Pl, matrix_family_bilinear_form ((siegel_family_product PrimeMeasure_12.variable_change_equiv (fun i => (J (PrimeMeasure_12.pair_coordinate e π i)).toEquivariantApproximation.toInv_100) u).Y
          (fun o => combine_residue_families_1 (fun i => B' o (PrimeMeasure_12.pair_coordinate e π i)) (fun i => Z o (PrimeMeasure_12.pair_coordinate e π i))))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o i => B' o (PrimeMeasure_12.pair_coordinate e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG PrimeMeasure_12.variable_change_equiv (fun i => st (PrimeMeasure_12.pair_coordinate e π i)) m l L q₀
      (fun i => N (PrimeMeasure_12.pair_coordinate e π i)) (fun i => Q (PrimeMeasure_12.pair_coordinate e π i)) H
      (PrimeMeasure_12.ultrascale_bounds_pair_reindex e hC π) (fun i => J (PrimeMeasure_12.pair_coordinate e π i)) u hu _ _
      (PrimeMeasure_12.uniformization_reindex_1 e h_mem_481 π)
  have hI : ∀ i : h_arg_11590, matrix_family_bilinear_form ((J (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y (fun o => combine_residue_families_1 (B' o) (Z o) (e (Sum.inr i))))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact FiniteIndexData.uniformization_comp_1 (PrimeMeasure_12.padic_condition_of_surjective φ hφ) _ h_mem_481
    have h_le_5239 : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.hundred_le_Q α)
      gcongr
    have h_loc_2990 : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.pointwise_pos α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hR.2.2.2.1
    have h_loc_14710 : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ pol_110) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.eight_le_level α)
    have h := h₃ w sc g (FiniteMeasureScaleBounds.mono hc₃ hR) h_loc_14710 q₀ hC.prime hC.prime_le_scale l L hC.weight_sequence_bounds hC.exp_ceil_log_le (st α) m
      hC.depth (hC.concatenate_intervals α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) h_le_5239 h_loc_2990 (J α)
      (fun o => B' o α) (fun o => Z o α) h_loc_7251
    have hY : (fun o => combine_residue_families_1 (B' o) (Z o) α) = valuation_of_directional_difference (fun o => B' o α) (exists_uniform_adjoint_residual_bound fun o => Z o α) := by
      funext o
      simp [combine_residue_families_1, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [hY]
    exact h
  have h_loc_986 : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_arg_11590 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have h_loc_23734 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have h_mem_2399 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP h_mem_2399
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP h_mem_2399
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have h_loc_15975 : (0 : ℝ) ≤ Fintype.card h_arg_11590 := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card h_arg_11590) ≤ sc.T := by linarith
  have h_loc_10516 : ((Fintype.card Pl : ℝ) + Fintype.card h_arg_11590) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card h_arg_11590) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
    nlinarith
  nlinarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularMeasure
