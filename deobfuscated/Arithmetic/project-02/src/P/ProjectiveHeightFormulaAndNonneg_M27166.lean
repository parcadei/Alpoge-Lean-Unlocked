module
public import P.ProjectiveImageCriterion_M60333

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 NumberField IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_nonneg (w : FinitePlace F) (x : F) : 0 ≤ w x := by
  conv_rhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply]
  exact norm_nonneg _

private theorem finite_place_pow (v : HeightOneSpectrum (𝓞 F)) (c : F) (d : ℕ) :
    FinitePlace.mk v c ^ d = FinitePlace.mk v (c ^ d) := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, map_pow, norm_pow]

private theorem finite_place_lt_iff_valuation_lt (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

theorem finite_place_point_iff_eval_lt (P : Pair) (y : Fin (P.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) :
    finite_place_point_condition_1 P y (FinitePlace.mk v) ↔
      ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j := by
  unfold finite_place_point_condition_1
  refine forall_congr' fun j => exists_congr fun b => ?_
  rw [finite_place_pow, finite_place_lt_iff_valuation_lt, map_pow]

theorem projective_height_eq_residue_sum (P : Pair) (y : Fin (P.M + 1) → F) :
    P.projective_height_1 y = (∑ᶠ (w) (_ : finite_place_point_condition_1 P y w), log_residue_norm w) / finrank ℚ F := by
  let e : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal, FinitePlace.maximalIdeal_mk⟩
  unfold Pair.projective_height_1
  congr 1
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (e w) = w := FinitePlace.mk_maximalIdeal w
  have hm := finite_place_point_iff_eval_lt P y (e w)
  rw [hw] at hm
  simp only [← hm]
  rfl

theorem finite_places_of_nonzero_eval (P : Pair) (y : Fin (P.M + 1) → F) (h : ∃ j, aeval y (P.g j) ≠ 0) :
    {w : FinitePlace F | finite_place_point_condition_1 P y w}.Finite := by
  obtain ⟨j, hj⟩ := h
  have hy : ∀ b, {w : FinitePlace F | 1 < w (y b)}.Finite := by
    intro b
    by_cases hb : y b = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (y b) := hw
      rw [hb, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hb).subset fun w hw => ne_of_gt hw
  refine ((FinitePlace.hasFiniteMulSupport hj).union (Set.finite_iUnion hy)).subset fun w hw => ?_
  have h_loc_14297 : finite_place_point_condition_1 P y w := hw
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt, not_not] at hn
  obtain ⟨b, hb⟩ := h_loc_14297 j
  rw [hn.1] at hb
  exact hb.not_ge (pow_le_one₀ (finite_place_nonneg w (y b)) (hn.2 b))

theorem projective_height_formula_and_nonneg : arithmetic_mv_polynomial_condition_1 := by
  intro P F _ _ y
  refine ⟨projective_height_eq_residue_sum P y, ?_, finite_places_of_nonzero_eval P y⟩
  rw [projective_height_eq_residue_sum]
  refine div_nonneg (finsum_nonneg fun w => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  unfold log_residue_norm
  exact Real.log_natCast_nonneg _

end w_arith.V.AffineRatioCover
