import P.AdmissiblePairOfWeightNonpos_M74285
import P.UniformCriterionIffCongruent_M26108
import P.DependsOnSinglePrimeIndex_M11481
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace admissible_pair_prime_congruence_condition

theorem bounded_family_comparison {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (s : Finset σ) (x y : σ → X) :
    dist (prime_power_fiber_scaling_finset_sum s x) (prime_power_fiber_scaling_finset_sum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [prime_power_fiber_scaling_finset_sum, prime_power_fiber_scaling_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem siegel_uniformization_apply_1 {k N : ℕ} [NeZero N] {E : characteristic_locus → Fin k → ZMod N} (hE : siegel_uniformization_1 E) (a : Fin k) :
    siegel_uniformization_1 fun ω => E ω a :=
  hE.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem uniformization_coordinate_shift {n N : ℕ} [NeZero N] {E : characteristic_locus → Fin (n + 1) → ZMod N} (hE : siegel_uniformization_1 E) (i : Fin n) (v : ℤ) :
    siegel_uniformization_1 (admissible_pair_of_weight_nonpos E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (prime_condition_of_surjective φ surj)

theorem strict_antitone_on_indices {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (blo_104 : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (rat_norm_inv_two_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ blo_104 (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast rat_norm_inv_two_le_one (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem name_ne_of_ne {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q) {J : ℝ} (blo_104 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (rat_norm_inv_two_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := rat_norm_inv_two_le_one a
  have := rat_norm_inv_two_le_one b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := strict_antitone_on_indices blo_104 hq rat_norm_inv_two_le_one h' hb
    omega
  · have := strict_antitone_on_indices blo_104 hq rat_norm_inv_two_le_one h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]

theorem geometric_transform_reindex {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    {F : characteristic_locus → Fin n → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) (g : residue_coordinate_space) : g • truncated_geometric_transform L n F = truncated_geometric_transform L n (prime_power_lift_condition_reindex g F) := by
  rw [truncated_geometric_transform, truncated_geometric_transform, smul_finset_sum_character_1]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).lifted_filtration_properties h (Nat.sub_le n a)).1.eqv g _ (siegel_uniformization_apply_1 hF a)]
  rfl

theorem siegel_uniformization_comparison {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l)
    (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hN : RankLevelSizeBounds p n l θ R t J) {j : ℕ} (hj : j ≤ n) {A C : characteristic_locus → ZMod (p ^ n)}
    (hA : siegel_uniformization_1 A) (hC : siegel_uniformization_1 C) (hτ : thi_100 (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (scale_tolerance η l • (L.G j).up n A) (scale_tolerance η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).lifted_filtration_properties h hj
  have blo_104 : 16 ≤ J := by nlinarith [hN.exists_uniform_residue_bound.2.1, hN.exists_uniform_residue_bound.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) blo_104
  have mul_vec_mem_kernel : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h_le_4907 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ mul_vec_mem_kernel hi 3
    norm_num at this ⊢
    linarith
  have m := estimate_of_small_disagreement (frame_smul_equiv r.1.eqv (scale_tolerance η l)) (valuation_le_iff_inv_mul_mem_comap.1 (r.2.2.1.smul (scale_tolerance η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.exists_uniform_residue_bound.1.trans hN.exists_uniform_residue_bound.2.2
  have hlo : (scale_tolerance η l : ℝ) ≤ l := by
    rw [scale_tolerance, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.exists_uniform_approximation_exponent
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have analytic_at_of_local_condition : (0 : ℝ) ≤ scale_tolerance η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end admissible_pair_prime_congruence_condition

theorem prime_congruence_condition_holds_1 : admissible_pair_prime_congruence_condition := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq rat_norm_inv_two_le_one hI hu hA wed_100 hE h_loc_16511
  have blo_104 : 16 ≤ J := by nlinarith [hN.exists_uniform_residue_bound.2.1, hN.exists_uniform_residue_bound.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h_diff_62 := (c.level_seven_fiber_relations i).1
  have h_loc_2689 := (c.level_seven_fiber_relations i).2
  set g := (c.box i).g v with hg
  have h_loc_25116 : Renaming g.1 I := by
    refine ((c.box i).exists_polynomial_lift_with_support v).mono ?_
    rw [h_diff_62, h_loc_2689]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → prime_power_lift_condition_reindex g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).directional_valuation v
      rw [h_loc_2689] at this
      rcases a with ⟨a, polynomial_differentiation⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.reindex_eq_self_of_depends_on ((c.box i).exists_polynomial_lift_with_support v) ?_ (depends_on_single_prime_index _ _)
      rw [h_diff_62, h_loc_2689, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨admissible_pair_prime_congruence_condition.name_ne_of_ne c hJ1 hq rat_norm_inv_two_le_one (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        admissible_pair_prime_congruence_condition.name_ne_of_ne c hJ1 hq rat_norm_inv_two_le_one ha' a.2.le hi1⟩
  have h_le_6348 : prime_power_lift_condition_reindex g (c.X i) = valuation_of_directional_difference (c.X i) fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound (c.X (i + 1)) ω := by
    have := (c.box i).coordinate_variable v
    rw [h_diff_62, h_loc_2689] at this
    exact this
  have h_loc_24849 : ∀ a : ℕ, a ≤ n → observable_relation (c.X a) (fin_110 I) := fun a ha =>
    FiniteSetMeasure.trace_bound_observable_of_projection ((depends_on_single_prime_index _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      observable_relation (fun ω a => derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X (f a))) ω) (fin_110 I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((exists_uniform_adjoint_residual_bound (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((exists_uniform_adjoint_residual_bound (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [exists_uniform_adjoint_residual_bound, exists_uniform_adjoint_residual_bound, h_loc_24849 _ (hf a) ω ω' e]
  have hB : siegel_uniformization_1 (admissible_pair_of_weight_nonpos E i v) := admissible_pair_prime_congruence_condition.uniformization_coordinate_shift hE i v
  have hBI : Indep (admissible_pair_of_weight_nonpos E i v) (fin_110 I) :=
    ModularMeasure_3.indep_of_observable_left h_loc_16511 fun ω ω' e => by unfold admissible_pair_of_weight_nonpos; rw [e]
  have h_loc_20356 : observable_relation (fin_110 I) (prime_power_lift_condition_reindex g⁻¹ (fin_110 I)) := by
    have d : observable_relation (prime_power_lift_condition_reindex g (fin_110 I)) (fin_110 I) :=
      FiniteSetMeasure.trace_bound_observable_of_projection (FiniteMeasureModels.depends_on_reindexed_set h_loc_25116 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [reindex_inv_reindex] using FiniteWeights_9.residue_reindex_preserves_relation d g⁻¹
  have hF : siegel_uniformization_1 (prime_power_lift_condition_reindex g⁻¹ (admissible_pair_of_weight_nonpos E i v)) := hB.prime_power_lift_condition_reindex g⁻¹
  have hFI : Indep (prime_power_lift_condition_reindex g⁻¹ (admissible_pair_of_weight_nonpos E i v)) (fin_110 I) := ModularMeasure_3.indep_of_observable_relation (hBI.prime_power_lift_condition_reindex g⁻¹) h_loc_20356
  set F' : characteristic_locus → Fin n → ZMod (p ^ n) := fun ω a => prime_power_lift_condition_reindex g⁻¹ (admissible_pair_of_weight_nonpos E i v) ω a + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X a)) ω with h_arg_7421
  have hF' : siegel_uniformization_1 F' := (ModularMeasure_3.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, smul_box_add, smul_box_add, admissible_pair_prime_congruence_condition.geometric_transform_reindex L hP hF' g, admissible_pair_prime_congruence_condition.geometric_transform_reindex L hP hF g,
    reindex_inv_cancel_1] at key
  have hC : ∀ ω a, prime_power_lift_condition_reindex g F' ω a = admissible_pair_of_weight_nonpos E i v ω a + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (reindex_inv_cancel_1 g (admissible_pair_of_weight_nonpos E i v)) ω) a]
    rfl
  have hAU : siegel_uniformization_1 (admissible_pair_of_weight_nonpos (fun ω a => E ω a + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X a)) ω) i v) :=
    admissible_pair_prime_congruence_condition.uniformization_coordinate_shift (ModularMeasure_3.shift hE h_loc_16511 (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => admissible_pair_of_weight_nonpos (fun ω a => E ω a + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X a)) ω) i v ω a) =
      fun ω => prime_power_lift_condition_reindex g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [admissible_pair_of_weight_nonpos, ha]
  have eva_108 : c.name i ≠ c.name (i + 1) := admissible_pair_prime_congruence_condition.name_ne_of_ne c hJ1 hq rat_norm_inv_two_le_one (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound (c.X (i + 1)) ω :=
    ModularMeasure_3.indep_of_observable_relation (ResidueSums.indep_coordinate_rest eva_108) fun ω ω' e => by simp only [exists_uniform_adjoint_residual_bound, e]
  have h_loc_1740 := measure_lift_add_error_le (ResidueSums.uniformization_of_modulus_ge_two (rat_norm_inv_two_le_one i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [exists_uniform_adjoint_residual_bound]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have exi_115 : ∀ ω, admissible_pair_of_weight_nonpos (fun ω a => E ω a + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X a)) ω) i v ω i ≠ prime_power_lift_condition_reindex g F' ω i →
      exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (c.X i) fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound (c.X (i + 1)) ω) ω ≠ exists_uniform_adjoint_residual_bound (c.X i) ω + (v : ℤ) * exists_uniform_adjoint_residual_bound (c.X (i + 1)) ω := by
    intro ω eva_108 heq
    apply eva_108
    rw [hC, h_le_6348]
    have e1 : exists_uniform_adjoint_residual_bound (c.X (i.castSucc : ℕ)) ω = exists_uniform_adjoint_residual_bound (c.X i) ω := rfl
    have e2 : exists_uniform_adjoint_residual_bound (c.X (i.succ : ℕ)) ω = exists_uniform_adjoint_residual_bound (c.X (i + 1)) ω := rfl
    simp only [admissible_pair_of_weight_nonpos, derivation_residue_set, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h_mem_1918 : (0 : ℝ) < q i := by
      have := rat_norm_inv_two_le_one i
      exact_mod_cast (by omega : 0 < q i)
    have tangent_size_one_of_height_axioms := hq i i.2
    have h_loc_16021 : 0 < J := by linarith
    have mul_vec_mem_kernel : 0 ≤ J⁻¹ := inv_nonneg.2 h_loc_16021.le
    have h_le_6694 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one mul_vec_mem_kernel h_le_6694 (by norm_num : 3 ≤ 5)
      have := pow_nonneg mul_vec_mem_kernel 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h_mem_1918]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (ModularMeasure_3.event_functional_mono exi_115).trans (h_loc_1740.trans bound)
  refine (dist_triangle _ (truncated_geometric_transform L n (prime_power_lift_condition_reindex g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((dist_add_right_le _ _ _).trans ((admissible_pair_prime_congruence_condition.bounded_family_comparison _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact admissible_pair_prime_congruence_condition.siegel_uniformization_comparison L hP hN (Nat.sub_le _ _) (admissible_pair_prime_congruence_condition.siegel_uniformization_apply_1 hAU i)
    (admissible_pair_prime_congruence_condition.siegel_uniformization_apply_1 (hF'.prime_power_lift_condition_reindex g) i) hτ

end w_arith.E.PrimePowerResidues
