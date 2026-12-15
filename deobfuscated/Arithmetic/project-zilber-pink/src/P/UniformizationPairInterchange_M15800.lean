module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.BoundedParameterSetOfLoc_M68071
public import P.FrameMatrixMulApplyMono_M48652
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.ExistsWeightedFiberApproximation_M11466

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem uniformization_pair_interchange {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : characteristic_locus → ZMod q} (hL : siegel_uniformization_1 L)
    {c : characteristic_locus → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : characteristic_locus → Fin v'}
    (h_loc_15028 : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : siegel_uniformization_1 (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have wed_100 : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, wed_100 x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h_loc_21736 : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [h_loc_21736, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact h_loc_15028 ω
  rw [heq]
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hL _

theorem uniform_remainder_pair {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : characteristic_locus → ZMod q} (hL : siegel_uniformization_1 L) {c : characteristic_locus → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : characteristic_locus → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E V ∧
      modular_event_bound ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (exists_uniform_adjoint_residual_bound L) ∧
      modular_event_bound ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (exists_uniform_adjoint_residual_bound c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : characteristic_locus → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with h_le_5730
  have h_loc_13978 : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [h_le_5730, ZMod.val_natCast]
  obtain ⟨h_arg_12495, -, hind⟩ := uniform_pair_iff.mp (uniformization_pair_interchange hq' hL (c := X₀) h_loc_13978 (Rx := V) hV)
  obtain ⟨E, Q, h_le_784, h_arg_14802, hpr⟩ := exists_uniform_indep_residue_pair (q := Ω) (m := m) hm h_arg_12495 hind
  have h_loc_22855 : siegel_uniformization_1 E := (uniform_pair_iff.mp h_le_784).1
  have h_loc_24041 : Indep E V := h_arg_14802.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, exists_uniform_adjoint_residual_bound X₀ ω = exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← h_loc_13978 ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, h_loc_22855, h_loc_24041, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.finite_polynomial_system_estimate h_loc_22855 h_loc_24041 fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (frame_matrix_mul_apply_mono (B := fun ω => exists_uniform_adjoint_residual_bound X₀ ω ≠ exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) fun ω eva_108 heq => eva_108 ?_) hpr
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.finite_polynomial_system_estimate h_loc_22855 h_loc_24041 fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (frame_matrix_mul_apply_mono (B := fun ω => exists_uniform_adjoint_residual_bound X₀ ω ≠ exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) fun ω eva_108 heq => eva_108 ?_) hpr
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem FlatUltrafilterModel.InvariantPairApproximation.uniform_remainder {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) (local_section_transform : w.InvariantPairApproximation sc qc a) {L : characteristic_locus → ZMod q} (hL : siegel_uniformization_1 L)
    {c : characteristic_locus → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (h_mem_2487 : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (local_section_transform.Y c ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have h_loc_22210 := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he0 := sc.ramification_index_pos
  have h_loc_6344 := sc.linear_count_le_log_cube
  have h_le_4907 := sc.tau_pos
  have h_le_2088 := sc.tau_eq_1
  have hΛ := sc.bound_trans_eq
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_9387 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at h_loc_6344
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
    exact h_le_2088.trans (pow_le_one₀ (div_nonneg he0.le adj_101.le) h1)
  set X := sc.G / sc.e with h_loc_21112
  have h_loc_22188 : 1 / sc.e ≤ X := div_le_div_of_nonneg_right continuous_matrix_eq he0.le
  have hGX : sc.G ≤ X := by rw [h_loc_21112, le_div_iff₀ he0]; nlinarith
  have h_loc_17865 : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have h_le_2912 : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul hle_120 h_loc_17865 adj_101.le (by linarith)
      _ = X := by rw [h_loc_21112]; ring
  have h_loc_7209 : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_le_169 : sc.T ≤ X := hle_120.trans hGX
  have h_le_3583 : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul h_le_169 h_loc_22188 (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have h_loc_12064 : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have h_lt_432 : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : characteristic_locus → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, h_lt_432 ω⟩ with h_arg_13208
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have h_loc_11553 : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have h_loc_10340 : siegel_uniformization_1 V := by
    have h_loc_13978 : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (uniform_pair_iff.mp (uniformization_pair_interchange hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) h_loc_13978 (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have h_loc_5753 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have analytic_polynomial_condition_94 : H V ≤ sc.T := by
    rw [siegel_uniformization_1.H h_loc_10340, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) h_loc_5753
      _ ≤ sc.T := J.measure_eq_1
  have h_loc_19320 : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : siegel_uniformization_1 c :=
    (uniform_pair_iff.mp (uniformization_pair_interchange hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, h_loc_19320 ω⟩) fun _ => rfl)).1
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (L ω).val / Ω) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction V :=
    valuation_matrix_eq_of_same_fibers (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [h_le_6571]
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction V with h_loc_13165
  refine le_trans (antitone_dist_parallel_rays F (local_section_transform.Y c) (J.Y L) hr) ?_
  show dist (local_section_transform.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := weighted_fiber_estimate_of_entropy w h_loc_11553 hN1 he0 (by linarith) (by rw [Real.sq_sqrt adj_101.le]; exact analytic_polynomial_condition_94)
  rw [Real.sq_sqrt adj_101.le] at hF
  have hF0 : F.mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local h_loc_11553)).1
  set δ := sc.e / 10 with h_arg_13908
  have prime_bound_le : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have h_le_389 : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', h_arg_6542, h_arg_5353⟩ := local_section_transform.approx c hcu
  obtain ⟨B', h_loc_9837, h_arg_1048⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, h_arg_2609, -⟩ := exists_weighted_fiber_approximation_1 w h_arg_6542 hF0 hF prime_bound_le hδ1 continuous_matrix_eq h_le_389 rfl rfl
  obtain ⟨v₂, hv₂, h_arg_2206, -⟩ := exists_weighted_fiber_approximation_1 w h_loc_9837 hF0 hF prime_bound_le hδ1 continuous_matrix_eq h_le_389 rfl rfl
  have hx₁ : w.WeightedFiberEstimate (local_section_transform.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (local_section_transform.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (local_section_transform.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (local_section_transform.Y c) + dist F F) := add_le_add h_arg_2609 (dist_translate_scaled_sum _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.WeightedFiberEstimate (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add h_arg_2206 (dist_translate_scaled_sum _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with h_loc_17124
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with h_loc_10744
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [h_loc_10744, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have h_mem_130 : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have FreeGradedGenerators : sc.ω.hol_101 sc.e _ := local_section_transform.names c hcu
  have M2 : sc.ω.hol_101 sc.e _ := J.names L hL
  have lie_word_functional_list := w.polynomial_exception_bound (local_section_transform.approx c hcu) hF prime_bound_le hSA h_mem_130 hK0 sc.ω
  have analytic_index_list_1 := w.polynomial_exception_bound (J.approx L hL) hF prime_bound_le hSA h_mem_130 hK0 sc.ω
  have hfin := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω FreeGradedGenerators M2) lie_word_functional_list) analytic_index_list_1
  replace hfin : sc.ω.hol_101 (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.map_105 P (local_section_transform.Y c ⊞₂ F)) (w.A.map_105 P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P h_loc_14536 hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have h_loc_19448 := (sc.exists_computable_growth_exponent P h_loc_14536).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_loc_19757 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have h_ne_zero_348 : (0 : ℝ) < Ω := by linarith
    have h_loc_3700 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ h_ne_zero_348, h_loc_19757]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have h_loc_11665 : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [h_loc_19757]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left h_ne_zero_348.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, h_loc_22855, h_loc_24041, h_loc_425, h_loc_6867⟩ := uniform_remainder_pair hq hqc hL hc hV ((P : ℕ) ^ sc.n) h_loc_11665
    have d1 := h1 _ ⟨h_loc_6867.1, h_loc_6867.2.trans h_loc_3700⟩
    have d2 := h2 _ ⟨h_loc_425.1, h_loc_425.2.trans h_loc_3700⟩
    have h_loc_5014 : w.A.map_105 P F = witt_lift_matrix_condition (w.A.res P) V := residue_map_valuation_matrix P h_loc_11553
    have h_loc_19963 := (w.uniform_translate_of_indep local_section_transform.concatenate_intervals local_section_transform.le_one P h_loc_11553 h_loc_22855 h_loc_24041
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.uniform_translate_of_indep J.concatenate_intervals J.le_one P h_loc_11553 h_loc_22855 h_loc_24041
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (dist_translate_scaled_sum (w.A.map_105 P (local_section_transform.Y c)) (witt_lift_matrix_condition (w.A.res P) V)
      (w.con_100 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (witt_lift_matrix_condition (w.A.res P) V))
    have matrix_submodule_bound_combined := (dist_translate_scaled_sum (w.con_100 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (witt_lift_matrix_condition (w.A.res P) V) (w.A.map_105 P (J.Y L)) (witt_lift_matrix_condition (w.A.res P) V))
    rw [dist_self] at t1 matrix_submodule_bound_combined
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.map_105 P (local_section_transform.Y c) ⊞₂ witt_lift_matrix_condition (w.A.res P) V)
      ((w.con_100 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ witt_lift_matrix_condition (w.A.res P) V)
      ((w.con_100 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ witt_lift_matrix_condition (w.A.res P) V)
      (w.A.map_105 P (J.Y L) ⊞₂ witt_lift_matrix_condition (w.A.res P) V)
    have t2 : dist ((w.con_100 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        witt_lift_matrix_condition (w.A.res P) V) ((w.con_100 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        witt_lift_matrix_condition (w.A.res P) V) = 0 := by rw [h_loc_19963, dist_self]
    have hmid : dist (w.A.map_105 P (local_section_transform.Y c) ⊞₂ w.A.map_105 P F) (w.A.map_105 P (J.Y L) ⊞₂ w.A.map_105 P F) ≤
        2 * sc.e := by
      rw [h_loc_5014]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.map_105 P (local_section_transform.Y c ⊞₂ F)) (w.A.map_105 P (local_section_transform.Y c) ⊞₂ w.A.map_105 P F)
      (w.A.map_105 P (J.Y L) ⊞₂ w.A.map_105 P F) (w.A.map_105 P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt adj_101.le
  have h_loc_24654 : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have h_le_7989 : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h_loc_22188 2
  have h_le_6691 : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [h_arg_13908, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [h_loc_17124]; ring
  have analytic_germ_condition_holds : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [h_loc_17124]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_le_1798 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ratio_le_one_tenth h_loc_7209 ?_ hΛ
    rw [h_loc_10744, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [h_loc_17124]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have h_le_2926 : S₁ ≤ 15 * X ^ 2 := by linarith
  have h_le_930 : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with h_arg_2607
  have h_mem_1797 : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with h_arg_12432
  have h_le_3405 : 0 < K' := by positivity
  have h_loc_11363 : √(8 * S' * K') = sc.e / 10 := by
    rw [h_arg_12432, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have h_le_6001 : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have h_loc_12726 : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ prime_bound_le]; linarith
  have exh_100 : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hle_124 : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg h_loc_12726
  have h_le_6556 : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [h_arg_13908, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_le_2926 (by norm_num)) (exh_100.trans h_le_6556) hle_124 (by positivity)
    have h_loc_102 : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_le_1384 : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [h_arg_13908, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [h_arg_2607]; ring
  have h_le_8804 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ratio_le_one_tenth h_loc_7209 ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [h_arg_2607]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [h_arg_12432, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [h_arg_2607]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.weighted_fiber_comparison hx₁ hx₂ prime_bound_le h_le_6001 h_le_6001 h_le_3405 sc.ω hfin (by linarith)
  rw [h_loc_11363] at hdist
  linarith

end com_125
