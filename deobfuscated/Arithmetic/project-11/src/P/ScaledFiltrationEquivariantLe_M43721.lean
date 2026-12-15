import P.AdmissiblePairOfWeightNonpos_M74285
import P.MeasureLiftAddErrorLe_M30674

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : characteristic_locus → ZMod Q} {a : W.M.F} {y : ReductionCompatible W j}

private theorem div_le_inv_pow_five (blo_104 : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ h_ne_zero_368, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem inv_fifth_sum_le_half_fourth (blo_104 : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) blo_104
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem exists_independent_siegel_uniformization {Δ : Type} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X Z) (blo_104 : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ blo_104)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, h_loc_24041, hpr⟩ := ResidueSums.exists_subquotient_order_hom (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, h_loc_24041, le_trans (le_of_eq (ModularMeasure_3.frame_matrix_congr fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [derivation_residue_set, exists_uniform_adjoint_residual_bound]
  · push_cast
    exact div_le_inv_pow_five (by linarith) hpn

private theorem independent_shift_estimate {Γ : Type} {T : characteristic_locus → Γ} {S : Γ → ℤ} (hX : siegel_uniformization_1 X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (blo_104 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (mab_100 : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, MatrixNormScaling X id J T S g ∧ ∃ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => dist_le_of_rare_residue_error p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have h_loc_732 := hT.symm
  obtain ⟨g, h_le_6348, h_loc_1514⟩ := exists_group_morphism_mul (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX h_loc_732
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h_loc_16118, h_arg_2345, h_loc_11073⟩ := exists_independent_siegel_uniformization hX h_loc_732 (by linarith) hm hQ
  have h_le_6234 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inv_fifth_sum_le_half_fourth blo_104
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have h_loc_19354 : Indep (prime_power_lift_condition_reindex g E₀) T := h_loc_1514 ▸ h_arg_2345.prime_power_lift_condition_reindex g
  obtain ⟨h_loc_9427, h_arg_2318⟩ := ModularMeasure_3.uniform_independent_sub_observable (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (h_loc_16118.prime_power_lift_condition_reindex g) h_loc_19354
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨h_loc_1514, ?_⟩, _, h_loc_9427, h_arg_2318, mab_100 _ h_loc_9427 ?_, ?_⟩
  · rw [ModularMeasure_3.measure_eq_zero_of_forall_not_1 fun ω h => h (congrFun h_le_6348 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω :=
      ResidueSums.loc_map_two h_loc_16118.1 (hX.1.smooth_curve_pair_function fun ω ω' h => by simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]) fun u v => u ≠ v
    have exists_full_root_presentation := frame_matrix_reindex_eq g hloc
    have wrap := measure_lift_add_error_le (V := fun ω => S (T ω)) hX
      (ModularMeasure_3.indep_of_observable_relation h_loc_732 fun ω ω' h => by simp only [h]) hS
    refine (ModularMeasure_3.measure_le_add_of_cover (exists_full_root_presentation.trans_le h_loc_11073)
      (wrap.trans (div_le_inv_pow_five (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (inv_fifth_sum_le_half_fourth blo_104)
    simp only [not_not, prime_power_lift_condition_reindex, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun h_le_6348 ω
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := mab_100 E₀ h_loc_16118 (h_loc_11073.trans h_le_6234)
    have h_loc_10644 : (fun ω => dist_le_of_rare_residue_error p j ((fun ω => prime_power_lift_condition_reindex g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = prime_power_lift_condition_reindex g (dist_le_of_rare_residue_error p j ∘ E₀) := funext fun ω => by
      simp only [prime_power_reduction_eq_cast_hom hjn, map_sub, map_intCast, sub_add_cancel, prime_power_lift_condition_reindex, Function.comp_apply]
    rw [h_loc_10644, ← hy g _ (h_loc_16118.comp (residue_map_of_le hjn)), _root_.dist_smul]
    exact h₀

private theorem chain_estimate_of_scale_gap (ρ : ℝ≥0) (hX : siegel_uniformization_1 X) (hjn : j ≤ n) (blo_104 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (mab_100 : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    EquivariantAnalyticProjection X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := independent_shift_estimate hX hT (fun ω => (hS ω).1) hjn blo_104 hm hQ hy mab_100
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => dist_le_of_rare_residue_error p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = dist_le_of_rare_residue_error p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [residue_smul_comm W g ρ a, dist_smul_smul_1]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem measure_residue_disagreement_le (ρ : ℝ≥0) (hX : siegel_uniformization_1 X) (hjn : j ≤ n) (blo_104 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (mab_100 : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : ReductionCompatible W j} {b : ℝ} (hq : observable_family_close b y q) :
    reduction_parameter_condition X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, h_loc_24041, h₁, h₂⟩ := independent_shift_estimate hX hT hS hjn blo_104 hm hQ hy mab_100
  refine ⟨g, hg, ?_⟩
  have hind : Indep (dist_le_of_rare_residue_error p j ∘ E) (derivation_residue_set (p ^ j) (S ∘ T)) :=
    ModularMeasure_3.indep_of_observable_left (ModularMeasure_3.indep_of_observable_relation h_loc_24041 fun ω ω' h => by simp [derivation_residue_set, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (ModularMeasure_3.uniformization_of_pair_transform (hE.comp (residue_map_of_le hjn)) hB hind)
  rw [residue_smul_comm W g ρ a, ← smul_metric_cone_box, ← smul_metric_cone_box, dist_smul_smul_1]
  gcongr
  set B := derivation_residue_set (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω + B ω) ⊞₂ q B) (y (dist_le_of_rare_residue_error p j ∘ E) ⊞₂ q B) +
        dist (y (dist_le_of_rare_residue_error p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((dist_add_right_le _ _ _).trans h₂) hle)
          ((dist_add_right_le _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem filtration_chain_estimate (h_arg_5958 : admissible_pair_residue_condition) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : RankLevelSizeBounds p n l θ R t J)
    (hX : siegel_uniformization_1 X) (hjn : j ≤ n) (blo_104 : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (mab_100 : ∀ E : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : ReductionCompatible W j} {c : ℝ} (hr : Eqv r) (h_loc_11683 : Le r fun E => l • witt_lift_matrix_condition W E)
    (hc : observable_family_close c r fun E => ρ • y E) : Moc_103 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h_loc_16937
  obtain ⟨E₁, h_loc_9427, -, h_arg_14635⟩ := exists_independent_siegel_uniformization hX h_loc_16937.symm (by linarith) hm hQ
  obtain ⟨h, h_loc_16529, hind⟩ := h_arg_5958 (T := X) (Z := E) (E := E₁) h_loc_16937.symm h_loc_9427.1
  set E₀ := prime_power_lift_condition_reindex h E₁ with h_arg_11661
  have h_loc_16118 : siegel_uniformization_1 E₀ := h_loc_9427.prime_power_lift_condition_reindex h
  have h_loc_11073 : thi_100 (fun ω => E₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω :=
      ResidueSums.loc_map_two h_loc_9427.1 (hX.1.smooth_curve_pair_function fun ω ω' h => by simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((frame_matrix_reindex_eq h hloc).trans_le h_arg_14635)
    refine ModularMeasure_3.frame_matrix_congr fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun h_loc_16529 ω
    simp only [h_arg_11661, prime_power_lift_condition_reindex, Function.comp_apply, derivation_residue_set, exists_uniform_adjoint_residual_bound, hx]
  have h_le_6234 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inv_fifth_sum_le_half_fourth blo_104
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := dist_le_of_rare_residue_error p j ∘ E₀
  have hD : siegel_uniformization_1 D := h_loc_16118.comp (residue_map_of_le hjn)
  have h_loc_24041 : Indep E (exi_114 E₀ X) := hind.symm
  have h_le_2865 := ModularMeasure_3.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE h_loc_24041
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h_loc_15195 := ModularMeasure_3.shift (f := D) hE h_loc_24041 fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have h_loc_7251 : siegel_uniformization_1 (exi_114 E D) :=
    ModularMeasure_3.uniformization_of_pair_transform hE hD (ModularMeasure_3.indep_of_observable_relation h_loc_24041 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) blo_104
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have exh_100 : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨h_loc_576, -, hJt⟩ := hN.exists_uniform_residue_bound
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := h_loc_576.trans hJt
  have h_loc_11946 : finite_alphabet_entropy_bound (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h_loc_19329 : thi_100 (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X) ω := by
      intro ω eva_108 heq
      refine eva_108 ?_
      simp only [D, Function.comp_apply, heq, derivation_residue_set, exists_uniform_adjoint_residual_bound, prime_power_reduction_eq_cast_hom hjn, map_intCast, id]
      push_cast
      rfl
    refine (ModularMeasure_3.event_functional_mono pt).trans (h_loc_11073.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) blo_104
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := h_loc_11946.uniformized_family_estimate hr h_loc_11683 h_le_2865.1 h_loc_15195.1 h_loc_19329
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.exists_uniform_approximation_exponent
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [dist_smul_smul_1]
    exact mul_le_mul_of_nonneg_left (mab_100 E₀ h_loc_16118 (h_loc_11073.trans h_le_6234)) ρ.2
  have h_ne_zero_817 := hc E D h_loc_7251
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((uniform_pair_bounded_comparison _ _ _).trans ha)
          ((dist_add_right_le _ _ _).trans (hF.trans hl))) h_ne_zero_817)
          ((uniform_pair_bounded_comparison _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem modular_condition_of_prime_residue (h_arg_5958 : admissible_pair_residue_condition) : prime_modular_condition_2 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn h_arg_6370 hy projection_intertwines_matrix mab_100
  have blo_104 : 16 ≤ J := by obtain ⟨-, h4, blo_104⟩ := hN.exists_uniform_residue_bound; nlinarith
  have hX : siegel_uniformization_1 X := h_arg_6370.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨-, hQ, -⟩ := h_arg_6370.size
  exact ⟨chain_estimate_of_scale_gap ρ hX hjn blo_104 projection_intertwines_matrix hQ hy mab_100, fun r c hr h_loc_11683 hc => filtration_chain_estimate h_arg_5958 hN hX hjn blo_104 projection_intertwines_matrix hQ mab_100 hr h_loc_11683 hc,
    fun q b hq => measure_residue_disagreement_le ρ hX hjn blo_104 projection_intertwines_matrix hQ hy mab_100 hq⟩

end w_arith.E.PrimePowerResidues
