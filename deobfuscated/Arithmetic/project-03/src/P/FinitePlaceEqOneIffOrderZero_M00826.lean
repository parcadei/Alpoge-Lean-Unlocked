module
public import P.DimensionDegreeBound_M83363
import P.PrimeWeight_M64143

public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField IsDedekindDomain Module Real Height Function
open Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1 Corollaries_1.DifferentialMatrixModel w_arith.V.EffectiveForm_1

variable {K : Type} [Field K] [NumberField K]

private lemma finite_place_eq_one_iff_order_zero (w : FinitePlace K) (y : K) :
    w y = 1 ↔ (FinitePlace.maximalIdeal w).valuation K y = 1 := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NNReal.coe_eq_one, ← map_one (WithZeroMulInt.toNNReal _)]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).injective.eq_iff

omit [NumberField K] in
private lemma singleton_minor_eq_translate {M : ℕ} (e : Fin M → K) (x : K) (a : Fin M) :
    coordinate_minor (witt_coordinate_lift_of_vector_1 e x) (fun _ _ ↦ 1) (fun _ : Unit ↦ .inr a) = translate_family e x a := by
  simp [coordinate_minor, Matrix.det_unique, witt_coordinate_lift_of_vector_1, translate_family]

private def local_coordinate_pair_condition {M : ℕ} (e e' : Fin M → K) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  PrimePowerLogWindow e v ∧ PrimePowerLogWindow e' v ∧ (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)

private lemma ideal_condition_of_nonunit_difference {M : ℕ} {e e' : Fin M → K} (he : admissible_tuple e)
    (lie_bracket_eq_zero_of_ne : admissible_tuple e') {x : K} {w : FinitePlace K} {a : Fin M}
    (hz : ∀ j, pair_product_coordinates e e' j ≠ 0 → w (pair_product_coordinates e e' j) = 1) (hx : w (x - e a) ≠ 1) :
    local_coordinate_pair_condition e e' x (FinitePlace.maximalIdeal w) := by
  set v := FinitePlace.maximalIdeal w
  have hunit : ∀ j, pair_product_coordinates e e' j ≠ 0 → v.valuation K (pair_product_coordinates e e' j) = 1 :=
    fun j hj ↦ (finite_place_eq_one_iff_order_zero w _).mp (hz j hj)
  refine ⟨fun b ↦ ⟨hunit (.inl (.inl b)) (he.2 b), fun c hbc ↦
      hunit (.inr (.inl (b, c))) (sub_ne_zero.mpr (he.1.ne hbc))⟩,
    fun b ↦ ⟨hunit (.inl (.inr b)) (lie_bracket_eq_zero_of_ne.2 b), fun c hbc ↦
      hunit (.inr (.inr (b, c))) (sub_ne_zero.mpr (lie_bracket_eq_zero_of_ne.1.ne hbc))⟩, ?_⟩
  rcases lt_or_gt_of_ne (mt (finite_place_eq_one_iff_order_zero w _).mpr hx) with h | h
  · exact .inr ⟨a, h⟩
  · refine .inl (lt_of_not_ge fun hx1 ↦ h.not_ge ?_)
    have h_loc_7203 : v.valuation K (e a) = 1 := hunit (.inl (.inl a)) (he.2 a)
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 h_loc_7203.le)

private lemma exists_nonunit_difference_of_ideal {M : ℕ} [NeZero M] {e e' : Fin M → K} {x : K}
    {w : FinitePlace K} (h : local_coordinate_pair_condition e e' x (FinitePlace.maximalIdeal w)) :
    ∃ a, w (x - e a) ≠ 1 := by
  obtain ⟨hg, -, hp | ⟨a, ha⟩⟩ := h
  · refine ⟨0, fun h1 ↦ hp.ne' ?_⟩
    rw [finite_place_eq_one_iff_order_zero, Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)] at h1
    exact h1
  · exact ⟨a, fun h1 ↦ ha.ne ((finite_place_eq_one_iff_order_zero w _).mp h1)⟩

theorem number_field_local_criterion : real_height_condition_1 := by
  intro M K _ _ e e' x E hM he lie_bracket_eq_zero_of_ne hx h_loc_18716
  classical
  have : NeZero M := ⟨hM.ne'⟩
  set u := translate_family e x with h_arg_6372
  have hu : ∀ a, u a ≠ 0 := fun a ↦ inv_ne_zero (sub_ne_zero.mpr (hx a))
  choose a ha using fun w : InfinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  choose b hb using fun w : FinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  have hia : ∀ w : InfinitePlace K, ⨆ i, w (u i) = w (u (a w)) := fun w ↦
    le_antisymm (ciSup_le (ha w)) (Finite.le_ciSup_of_le (a w) le_rfl)
  have hib : ∀ w : FinitePlace K, ⨆ i, w (u i) = w (u (b w)) := fun w ↦
    le_antisymm (ciSup_le (hb w)) (Finite.le_ciSup_of_le (b w) le_rfl)
  set S := ⋃ i, mulSupport fun w : FinitePlace K ↦ w (x - e i)
  have hS : S.Finite :=
    Set.finite_iUnion fun i ↦ FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx i))
  set g := fun w : FinitePlace K ↦
    if local_coordinate_pair_condition e e' x (FinitePlace.maximalIdeal w) then w_arith.V.AffineRatioCover.log_residue_norm w else 0
  have hg : (support g).Finite := hS.subset fun w hw ↦ by
    by_cases h : local_coordinate_pair_condition e e' x (FinitePlace.maximalIdeal w)
    · exact Set.mem_iUnion.mpr (exists_nonunit_difference_of_ideal h)
    · simp [g, h] at hw
  have h := h_loc_18716 (fun w _ ↦ .inr (a w)) (fun w _ ↦ .inr (b w))
    (fun w ↦ by rw [singleton_minor_eq_translate]; exact hu _)
    (fun w ↦ by rw [singleton_minor_eq_translate]; exact hu _)
  simp only [singleton_minor_eq_translate, ← h_arg_6372] at h
  obtain ⟨c, hcg, hc, h⟩ : ∃ c : FinitePlace K → ℝ, (∀ w, c w ≤ g w) ∧ (support c).Finite ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
        ∑ᶠ w : FinitePlace K, (log (w (u (b w))) - c w) ≤ E := by
    refine ⟨_, fun w ↦ ?_, ?_, h⟩
    · dsimp only [g]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨hz, -, eva_108⟩ := h1
        exact absurd (ideal_condition_of_nonunit_difference he lie_bracket_eq_zero_of_ne hz eva_108) h2
      · exact log_natCast_nonneg _
      · exact le_rfl
    · refine hS.subset fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      split_ifs at hw with h1
      · obtain ⟨-, -, eva_108⟩ := h1
        exact Set.mem_iUnion.mpr ⟨b w, eva_108⟩
      · exact absurd rfl hw
  have hL : (support fun w : FinitePlace K ↦ log (w (u (b w)))).Finite :=
    Set.Finite.subset
      (NumberFieldHeight.finite_support_sup_finite_places (Function.ne_iff.mpr ⟨0, hu 0⟩))
      fun w hw h1 ↦ hw (by simp only [← hib, h1, log_one])
  have hH : logHeight u = ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
      ∑ᶠ w : FinitePlace K, log (w (u (b w))) := by
    have hinf : ∀ w : InfinitePlace K, 0 < (⨆ i, w (u i)) ^ w.mult := fun w ↦ by
      rw [hia]
      exact pow_pos (w.pos_iff.mpr (hu _)) _
    have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (u i) := fun w ↦ by
      rw [hib]
      exact FinitePlace.pos_iff.mpr (hu _)
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.mpr ⟨0, hu 0⟩),
      log_mul (Finset.prod_pos fun w _ ↦ hinf w).ne' (finprod_ne_zero fun w ↦ (hfin w).ne'),
      log_prod fun w _ ↦ (hinf w).ne', log_finprod hfin]
    simp [hia, hib, log_pow]
  have h_loc_18941 : (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : PrimePowerLogWindow e v ∧ PrimePowerLogWindow e' v ∧
      (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ w, g w := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v ↦ ?_
    have wed_100 : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm v) = v :=
      FinitePlace.maximalIdeal_mk v
    rw [finsum_eq_if]
    simp only [g, local_coordinate_pair_condition, w_arith.V.AffineRatioCover.log_residue_norm, wed_100]
  have hex : (finrank ℚ K : ℝ) * exists_large_parameter_threshold e e' x = logHeight u - ∑ᶠ w, g w := by
    have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    simp only [exists_large_parameter_threshold, paired_integrals_eq_diagonal, family_height, ← h_arg_6372]
    rw [h_loc_18941]
    field_simp
  rw [finsum_sub_distrib hL hc] at h
  have := finsum_le_finsum hc hg hcg
  rw [hex, hH]
  linarith

end Corollaries_1.ArithmeticHeights_1
