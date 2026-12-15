module
public import P.TorsionValue_M53530
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

namespace Corollaries_1.WeierstrassBadReduction

open Corollaries_1 AbcStatement_1 IsDedekindDomain NumberField Real Module
open scoped Classical


section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F]

theorem finite_valuation_ne_zero (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    w.valuation F z ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hz

theorem order_neg_iff_one_lt_valuation (w : HeightOneSpectrum (𝓞 F)) (z : F) :
    finite_place_order w z < 0 ↔ 1 < w.valuation F z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [finite_place_order]
  · have h0 := finite_valuation_ne_zero w hz
    rw [finite_place_order, neg_lt_zero, WithZero.lt_log_iff_exp_lt h0, WithZero.exp_zero]

theorem order_pos_iff_valuation_lt_one (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    0 < finite_place_order w z ↔ w.valuation F z < 1 := by
  have h0 := finite_valuation_ne_zero w hz
  rw [finite_place_order, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]

theorem one_point_order_mul (w : HeightOneSpectrum (𝓞 F)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    finite_place_order w (a * b) = finite_place_order w a + finite_place_order w b := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul (finite_valuation_ne_zero w ha) (finite_valuation_ne_zero w hb)]
  ring

theorem finite_place_valuation_nat_cast_le_one (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) := (map_natCast _ n).symm
  rw [this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem finite_place_order_nat_cast_nonneg (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ finite_place_order w (n : F) := by
  rcases eq_or_ne (w.valuation F (n : F)) 0 with h | h
  · simp [finite_place_order, h]
  · rw [finite_place_order, neg_nonneg, WithZero.log_le_iff_le_exp h, WithZero.exp_zero]
    exact finite_place_valuation_nat_cast_le_one w n

theorem exists_extension_of_finite_place {L : Type} [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 F)) : ∃ (P : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      ∀ z : F, P.valuation L (algebraMap F L z) = w.valuation F z ^ e ∧
        finite_place_order P (algebraMap F L z) = e * finite_place_order w z := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, h_monic_31, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
  let P : HeightOneSpectrum (𝓞 L) := ⟨Q, h_monic_31.isPrime, hQb⟩
  have : P.asIdeal.LiesOver w.asIdeal := hQ
  refine ⟨P, w.asIdeal.ramificationIdx' P.asIdeal,
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal
      w.ne_bot), fun z => ?_⟩
  have wed_100 := HeightOneSpectrum.valuation_liesOver L w P z
  refine ⟨wed_100.symm, ?_⟩
  rw [finite_place_order, ← wed_100, WithZero.log_pow, nsmul_eq_mul, finite_place_order]
  ring

end MarkedSubalgebraFamily


theorem norm_embedding_eq_abs_norm_neg_order {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    ‖FinitePlace.embedding w z‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-finite_place_order w z) := by
  have wed_100 : w.valuation F z ≠ 0 := by simpa using hz
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ wed_100,
    WithZero.toAdd_unzero_eq_log wed_100]
  simp [finite_place_order]

theorem log_finite_place_eq_neg_order_mul_log_norm_2 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    log (FinitePlace.mk w z) = -(finite_place_order w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, norm_embedding_eq_abs_norm_neg_order w hz, Real.log_zpow]
  push_cast
  ring

theorem one_lt_abs_norm_maximal_ideal_1 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w

theorem finite_place_order_zero {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    finite_place_order w (0 : F) = 0 := by
  simp [finite_place_order]

theorem finite_support_place_order_1 {F : Type} [Field F] [NumberField F] (z : F) :
    (Function.support fun w : HeightOneSpectrum (𝓞 F) => finite_place_order w z).Finite := by
  by_cases hz : z = 0
  · subst hz
    simp [finite_place_order_zero]
  · have h : (Function.mulSupport fun v : FinitePlace F => v z).Finite :=
      FinitePlace.hasFiniteMulSupport hz
    refine (h.preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Set.mem_preimage, Function.mem_mulSupport, ne_eq]
    change ¬ FinitePlace.mk w z = 1
    rw [FinitePlace.mk_apply, norm_embedding_eq_abs_norm_neg_order w hz]
    have h1 := one_lt_abs_norm_maximal_ideal_1 w
    rw [zpow_eq_one_iff_right₀ (by positivity) h1.ne']
    simpa using hw

theorem finite_order_log_norm_sum {F : Type} [Field F] [NumberField F] {z : F} (hz : z ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), (finite_place_order w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      log (∏ v : InfinitePlace F, v z ^ v.mult) := by
    rw [Real.log_prod]
    · simp [Real.log_pow]
    · intro v _
      exact pow_ne_zero _ (ne_of_gt (InfinitePlace.pos_iff.mpr hz))
  have hfin : ∑ᶠ w : FinitePlace F, log (w z) = log (∏ᶠ w : FinitePlace F, w z) :=
    (Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hz)).symm
  have hcomp : ∑ᶠ w : HeightOneSpectrum (𝓞 F), (finite_place_order w z : ℝ) * log (Ideal.absNorm w.asIdeal) =
      -∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) := by
    rw [← finsum_neg_distrib]
    refine finsum_congr fun w => ?_
    rw [log_finite_place_eq_neg_order_mul_log_norm_2 w hz]
    ring
  have heq : ∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) =
      ∑ᶠ w : FinitePlace F, log (w z) :=
    finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm
      (f := fun v : FinitePlace F => log (v z))
  rw [hcomp, heq, hfin, hinf]
  have hpf := prod_abs_eq_one hz
  have hA : 0 < ∏ v : InfinitePlace F, v z ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr hz) _
  have hB : ∏ᶠ w : FinitePlace F, w z = (∏ v : InfinitePlace F, v z ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hpf
  rw [hB, Real.log_inv, neg_neg]

open Height in
theorem negative_order_log_sum_bound {F : Type} [Field F] [NumberField F] (z : F) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) +
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), ((max 0 (-finite_place_order w z) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  refine finsum_congr fun w => ?_
  change log⁺ (FinitePlace.mk w z) = _
  by_cases hz : z = 0
  · subst hz
    simp [finite_place_order_zero]
  · rw [FinitePlace.mk_apply, norm_embedding_eq_abs_norm_neg_order w hz]
    simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    rw [Real.log_zpow]
    have h1 := one_lt_abs_norm_maximal_ideal_1 w
    push_cast
    rw [max_mul_of_nonneg _ _ (Real.log_nonneg h1.le), zero_mul]

theorem sum_infinite_multiplicities {F : Type} [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq


section Lift

variable {F : Type} [Field F] (W : WeierstrassCurve F)

theorem torsion_invariant_base_change {K K' : Type} [Field K] [Algebra F K] [Field K']
    [Algebra F K']
    (f : K →ₐ[F] K') (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    f (torsion_point_invariant (W.baseChange K) p P) =
      torsion_point_invariant (W.baseChange K') p (WeierstrassCurve.Affine.Point.map (W' := W) f P) := by
  have hW : (W.baseChange K).map (f : K →+* K') = W.baseChange K' :=
    WeierstrassCurve.map_baseChange W f
  have hb₂ : (W.baseChange K').b₂ = f (W.baseChange K).b₂ := by
    rw [← hW, WeierstrassCurve.map_b₂]; rfl
  have h_ne_zero_235 : (W.baseChange K').b₄ = f (W.baseChange K).b₄ := by
    rw [← hW, WeierstrassCurve.map_b₄]; rfl
  have h_loc_19943 : (W.baseChange K').b₆ = f (W.baseChange K).b₆ := by
    rw [← hW, WeierstrassCurve.map_b₆]; rfl
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by
    rw [← hW, WeierstrassCurve.map_Δ]; rfl
  have hx : ∀ k : ℕ, ((k • WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0) =
      f ((k • P).xRep 0) := by
    intro k
    rw [← map_nsmul]
    generalize k • P = Q
    cases Q with
    | zero => exact (map_one f).symm
    | some x y h => rfl
  unfold torsion_point_invariant
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hx k]
  simp only [twoCubic_1, hb₂, h_ne_zero_235, h_loc_19943, map_add, map_mul, map_pow, map_ofNat]

theorem j_invariant_base_change {K : Type} [Field K] [Algebra F K] :
    jInv_1 (W.baseChange K) = algebraMap F K (jInv_1 W) := by
  simp [jInv_1, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem discriminant_base_change {K : Type} [Field K] [Algebra F K] :
    (W.baseChange K).Δ = algebraMap F K W.Δ := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

end Lift

theorem torsion_coordinates_global_bound {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_representation_space W) (x y : F) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h3 : 3 ≤ p)
    (hT : ∀ i, addOrderOf (T i) = p) (hxy : representation_coordinate_condition W p T x y) (hloc : serre_uniformity_question_3)
    (goal : Prop)
    (k : ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L), (∀ i, r i ≠ 0) →
      algebraMap F L x = r 0 + r 1 → algebraMap F L y = r 0 * r 1 →
      (∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ finite_place_order P (algebraMap F L (jInv_1 W)) → finite_place_order P (r i) ≤ 12 * (p - 1) * finite_place_order P (6 : L)) ∧
        (finite_place_order P (algebraMap F L (jInv_1 W)) < 0 →
          finite_place_order P (r i) ≤ (p - 1) * finite_place_order P (algebraMap F L (jInv_1 W)) ∨
          p * finite_place_order P (r i) = -(p - 1) * finite_place_order P (algebraMap F L (jInv_1 W)))) → goal) : goal := by
  have eva_108 : ∀ i, T i ≠ 0 := fun i h => by
    have h1 := hT i
    rw [h, addOrderOf_zero] at h1
    exact hp.one_lt.ne h1
  have hc : ∀ i, ∃ (a b : AlgebraicClosure F)
      (h : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular a b),
      T i = WeierstrassCurve.Affine.Point.some a b h := by
    intro i
    cases hTi : T i with
    | zero => exact absurd hTi (eva_108 i)
    | some a b h => exact ⟨a, b, h, rfl⟩
  choose a b hns hTi using hc
  let S : Set (AlgebraicClosure F) := Set.range a ∪ Set.range b
  let E := IntermediateField.adjoin F S
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField E := NumberField.of_module_finite F E
  let f : E →ₐ[F] AlgebraicClosure F := E.val
  have ha : ∀ i, a i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inl ⟨i, rfl⟩)
  have hb : ∀ i, b i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inr ⟨i, rfl⟩)
  have h_loc_21802 : ∀ i, (W.baseChange E).toAffine.Nonsingular ⟨a i, ha i⟩ ⟨b i, hb i⟩ := fun i =>
    (WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (f := f) f.injective
      ⟨a i, ha i⟩ ⟨b i, hb i⟩).mp (hns i)
  let T' : Fin 2 → (W.baseChange E).toAffine.Point := fun i =>
    WeierstrassCurve.Affine.Point.some _ _ (h_loc_21802 i)
  have is_unit_of_matrix_base_change : ∀ i, WeierstrassCurve.Affine.Point.map (W' := W) f (T' i) = T i := by
    intro i
    rw [hTi i]
    rfl
  have h_loc_11950 : ∀ i, addOrderOf (T' i) = p := by
    intro i
    rw [← hT i, ← is_unit_of_matrix_base_change i, addOrderOf_injective _ (WeierstrassCurve.Affine.Point.map_injective f)]
  have h_ne_zero_1018 : (W.baseChange E).Δ ≠ 0 := by
    rw [discriminant_base_change]
    exact (map_ne_zero _).mpr hΔ
  let r : Fin 2 → E := fun i => torsion_point_invariant (W.baseChange E) p (T' i)
  have hr : ∀ i, f (r i) = torsion_point_invariant _ p (T i) := by
    intro i
    rw [← is_unit_of_matrix_base_change i]
    exact torsion_invariant_base_change W f p (T' i)
  have h_loc_12753 := fun i => hloc E (W.baseChange E) p (T' i) h_ne_zero_1018 hp h3 (by convert h_loc_11950 i)
  refine k E r (fun i => (h_loc_12753 i).1) ?_ ?_ ?_
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.1, map_add, hr, hr]
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.2, map_mul, hr, hr]
  · intro P i
    have h := (h_loc_12753 i).2 P
    rw [j_invariant_base_change] at h
    exact h


end Corollaries_1.WeierstrassBadReduction
