import Mathlib
import P.FinrankFieldRange_M21031
import P.CurvePointBound_M13907
import P.ShiftedMatrixEntry_M56058
import P.WeierstrassArithmeticLaw_M59705
import P.CoordinateValuationCondition_M32849
import P.ContDiffClmApplyOfContDiff_M57328
import P.WeierstrassFieldConditionHolds_M29465
import P.AbelianRange_M74505
import P.OneLeAbsNormHeightOnePrime_M47083

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.DedekindModels

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem finite_place_abs_int_eq_one_of_not_dvd {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (hlo_148 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.finite_place_absolute_value w (m : F) = 1 := by
  obtain ⟨_, _, _, matrix_differential_eq, matrix_submodule_law, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 F w
  refine le_antisymm (matrix_differential_eq m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((matrix_submodule_law p hp hlo_148).2 m).mp ((matrix_differential_eq m).2.mpr hlt)

theorem finite_place_preservation {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (wei_121 : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.finite_place_absolute_value w (φ x) = Core.finite_place_absolute_value wei_121 x ^ c) (p : ℕ) (hlo_148 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ wei_121.asIdeal := by
  obtain ⟨_, _, _, matrix_differential_eq, _, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 F w
  obtain ⟨_, _, _, finsupp_identity, _, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 E wei_121
  have h1 : Core.finite_place_absolute_value w (p : F) < 1 := by
    have := ((matrix_differential_eq (p : ℤ)).2).mp (by simpa using hlo_148)
    simpa using this
  have h2 : Core.finite_place_absolute_value wei_121 (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra has_independent_restrictions
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp has_independent_restrictions)))
  have := ((finsupp_identity (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem nonsingular_weierstrass_local_bound (h_loc_22298 : G.dedekind_localization_condition)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (frame_residual : Fin 5 → E) (lL x1 mixed_anticommutator_eq_scaled_delta : L) (h : (MarkedLabel lL).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta)
    (N : ℕ) (hN : 5 ≤ N) (h_loc_11950 : addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N)
    (hy : ∀ i, ι (frame_residual i) = has_deriv_at_matrix_subst lL (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)) i)
    (p : ℕ) (hp : p.Prime) (h_le_2351 : ¬ p ∣ 6 * N) (CompatibleLevelCorrespondences : ℕ) (hMp : CompatibleLevelCorrespondences < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (hlo_148 : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : congruent_at_prime w lL (s lL)) (combine_arithmetic_bounds : ∀ a : L, Core.finite_place_absolute_value w a ≤ 1 → Core.finite_place_absolute_value w (s a - a) < 1) :
    ∃ wei_121 : HeightOneSpectrum (𝓞 (IntegralLieBracketBasis ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (IntegralLieBracketBasis ι ((s : L →+* L).comp ι))) ∈ wei_121.asIdeal ∧
      Real.log p ≤ Real.log (Core.finite_place_absolute_value wei_121 (IntegralLieBracketBasis.right ι ((s : L →+* L).comp ι) (frame_residual 0) -
        IntegralLieBracketBasis.left ι ((s : L →+* L).comp ι) (frame_residual 0)))⁻¹ ∧
      ∀ k ≤ CompatibleLevelCorrespondences, Core.local_taylor_congruence wei_121 (fun i => IntegralLieBracketBasis.left ι ((s : L →+* L).comp ι) (frame_residual i))
        (fun i => IntegralLieBracketBasis.right ι ((s : L →+* L).comp ι) (frame_residual i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 mixed_anticommutator_eq_scaled_delta h
  have h_loc_18181 : addOrderOf (Point.some (φ x1) (φ mixed_anticommutator_eq_scaled_delta) h') = N := by
    rw [← hm', addOrderOf_injective m hm, h_loc_11950]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_loc_11950]; omega)
  have hvs : ∀ i, has_deriv_at_matrix_subst (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ mixed_anticommutator_eq_scaled_delta) h')) i =
      φ (has_deriv_at_matrix_subst lL (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)) i) := by
    intro i
    have := (residue_matrix_condition_6.F.field_reduction L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have h_loc_24091 : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ abv_100 =>
    h_le_2351 (by exact_mod_cast abv_100)
  have h_loc_7281 : Core.finite_place_absolute_value w (2 * (N : L)) = 1 := by
    have := finite_place_abs_int_eq_one_of_not_dvd w p hp hlo_148 (2 * N) (fun hd => h_le_2351 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.finite_place_absolute_value w 3 = 1 := by
    have := finite_place_abs_int_eq_one_of_not_dvd w p hp hlo_148 3 (fun hd => h_le_2351 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ CompatibleLevelCorrespondences, Core.finite_place_absolute_value w (k.factorial : L) = 1 := by
    intro k hk
    have := finite_place_abs_int_eq_one_of_not_dvd w p hp hlo_148 (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.finite_place_absolute_value w lL = 1 := hcong.2.1
  have h1l : Core.finite_place_absolute_value w (1 - lL) = 1 := hcong.2.2.1
  have exists_bounded_automorphy_factor_1 : Core.finite_place_absolute_value w (φ lL) = 1 := finite_place_abs_eq_one_of_close w hl (hcong.2.2.2 : Core.finite_place_absolute_value w (φ lL - lL) < 1)
  have h_loc_23424 : Core.finite_place_absolute_value w (1 - s lL) = 1 := by
    refine finite_place_abs_eq_one_of_close w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, finite_place_abs_neg]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 L w
  have hint := residue_matrix_condition_6.C.coordinate_valuation_condition_1 L O lL N (by omega) ((hO _).2.mpr h_loc_7281) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 mixed_anticommutator_eq_scaled_delta h) (by rw [← h_loc_11950]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.finite_place_absolute_value w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.finite_place_absolute_value w mixed_anticommutator_eq_scaled_delta ≤ 1 := (hO mixed_anticommutator_eq_scaled_delta).1.mp hint.2
  have h_le_532 : ∀ k ≤ CompatibleLevelCorrespondences, Core.local_taylor_congruence w (has_deriv_at_matrix_subst lL (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)))
      (has_deriv_at_matrix_subst (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ mixed_anticommutator_eq_scaled_delta) h'))) k := fun k hk =>
    residue_matrix_condition_6.L.nondegenerate_matrix_conditions_hold L w N k lL x1 mixed_anticommutator_eq_scaled_delta (φ lL) (φ x1) (φ mixed_anticommutator_eq_scaled_delta) h h' hN h_loc_11950 h_loc_18181 h_loc_7281 h3 (hfac k hk)
      hl h1l exists_bounded_automorphy_factor_1 h_loc_23424 (combine_arithmetic_bounds x1 hx1) (combine_arithmetic_bounds mixed_anticommutator_eq_scaled_delta hy1) hs'
  obtain ⟨wei_121, c, hc, hwc⟩ := h_loc_22298 (IntegralLieBracketBasis ι τ) L (algebraMap (IntegralLieBracketBasis ι τ) L) w
  have definable_irreducible_chart_criterion : (fun i => algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.left ι τ (frame_residual i))) =
      has_deriv_at_matrix_subst lL (AddSubgroup.zmultiples (Point.some x1 mixed_anticommutator_eq_scaled_delta h)) := funext hy
  have h_loc_17049 : (fun i => algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.right ι τ (frame_residual i))) =
      has_deriv_at_matrix_subst (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ mixed_anticommutator_eq_scaled_delta) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have adj_101 : ∀ k ≤ CompatibleLevelCorrespondences, Core.local_taylor_congruence wei_121 (fun i => IntegralLieBracketBasis.left ι τ (frame_residual i)) (fun i => IntegralLieBracketBasis.right ι τ (frame_residual i)) k :=
    fun k hk => residue_matrix_condition_6.G.number_field_height_one_property_1 (IntegralLieBracketBasis ι τ) L (algebraMap (IntegralLieBracketBasis ι τ) L) w wei_121 c hc hwc _ _ k
      (by rw [definable_irreducible_chart_criterion, h_loc_17049]; exact h_le_532 k hk)
  have hmem := finite_place_preservation (algebraMap (IntegralLieBracketBasis ι τ) L) w wei_121 c hc hwc p hlo_148
  refine ⟨wei_121, hmem, ?_, adj_101⟩
  set t := IntegralLieBracketBasis.right ι τ (frame_residual 0) - IntegralLieBracketBasis.left ι τ (frame_residual 0) with ht
  have hlt : Core.finite_place_absolute_value wei_121 t < 1 := (adj_101 0 (Nat.zero_le _)).2.2.1
  have h_loc_17566 : ι (frame_residual 0) = lL := by rw [hy 0]; rfl
  have exc_101 : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (IntegralLieBracketBasis ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.right ι τ (frame_residual 0)) = s lL := by
      rw [← h_loc_17566]; rfl
    have e2 : algebraMap (IntegralLieBracketBasis ι τ) L (IntegralLieBracketBasis.left ι τ (frame_residual 0)) = lL := h_loc_17566
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, finite_module_eq, _, matrix_submodule_bound, _⟩ := residue_matrix_condition_6.G.dedekind_local_condition_holds_2 (IntegralLieBracketBasis ι τ) wei_121
  have h_loc_6042 := (matrix_submodule_bound p hp hmem).1
  have h_loc_4764 := finite_module_eq t hlt
  have hpos : 0 < Core.finite_place_absolute_value wei_121 t := AbsoluteValue.pos _ exc_101
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h_loc_18819 : (Ideal.absNorm wei_121.asIdeal : ℝ) ≤ (Core.finite_place_absolute_value wei_121 t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact h_loc_4764
  exact Real.log_le_log hp0 (h_loc_6042.trans h_loc_18819)

end

end residue_matrix_condition_6.F.DedekindModels
