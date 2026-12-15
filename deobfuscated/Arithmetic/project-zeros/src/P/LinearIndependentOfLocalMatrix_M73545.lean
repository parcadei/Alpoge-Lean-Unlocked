module

public import P.PadicPointProximity_M70871
public import P.ExistsPadicLiftOfInvariant_M10566
public import P.MatrixApplyNeBlock_M90876

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DiscreteScaleMatrices

open ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2.NumberFieldMatrices_2

def polynomial_matrix_induction_step (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem zmod_step_val (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (polynomial_matrix_induction_step q₁ m a t).val = a.val + q₁ * t.val := by
  unfold polynomial_matrix_induction_step
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def pair_coordinate_map_1 (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := polynomial_matrix_induction_step q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [zmod_step_val]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [zmod_step_val, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def residue_digit_equiv (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => polynomial_matrix_induction_step q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((pair_coordinate_map_1 q₁ m).symm (z j)).1, fun j => ((pair_coordinate_map_1 q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((pair_coordinate_map_1 q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((pair_coordinate_map_1 q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (pair_coordinate_map_1 q₁ m).apply_symm_apply (z j)

theorem upper_digits_combine {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.upper_digits q₁ m (fun j => polynomial_matrix_induction_step q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [ExtendedRiemannHypothesis_1.DiscreteScaleBounds.upper_digits, zmod_step_val]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def unimodular_residue_equiv {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem ultrafilter_specialization_estimate {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → characteristic_locus → mem_of_coordinate_extension D q₁) (T : characteristic_locus → Fin (r + 1) × ν → mem_of_coordinate_extension D m)
    (hU : siegel_uniformization_1 (exi_114 (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension D (q₁ * m))
      (c : (Fin (r + 1) × ν → mem_of_coordinate_extension D m) → Fin (r + 1) × ν → 𝓞 L),
      siegel_uniformization_1 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      thi_100 (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * exists_uniform_adjoint_residual_bound b (Z (x.2, l) o) ≠
          exists_uniform_adjoint_residual_bound b (X x o) + (q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * basis_element_size b ϖ ^ r / m := by
  classical
  let g := integral_basis_block_matrix b ϖ r ν
  let g' := integral_basis_block_matrix b (-ϖ) r ν
  have hgg : g * g' = 1 := matrix_mul_neg_eq_one b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := matrix_mul_neg_eq_one b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : characteristic_locus → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => polynomial_matrix_induction_step q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : siegel_uniformization_1 Y := by
    have := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (residue_digit_equiv _ q₁ m))
    exact this
  let coefficient_family_condition_1 : characteristic_locus → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have h_loc_344 : siegel_uniformization_1 coefficient_family_condition_1 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hY (unimodular_residue_equiv (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension D (q₁ * m) := fun y o e => coefficient_family_condition_1 o ((y.2, y.1), e)
  have int_109 : siegel_uniformization_1 (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_344
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ basis_element_size b ϖ ^ r := fun j => by
    have := matrix_row_sum_abs_le b (-ϖ) r ν j
    rwa [matrix_growth_neg] at this
  obtain ⟨matrix_reduction_of_auxiliary_bounds, hct⟩ := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_siegel_coefficient q₁ m g' hunit (basis_element_size b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → mem_of_coordinate_extension D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (matrix_reduction_of_auxiliary_bounds fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, int_109, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro hlo_168
  obtain ⟨x, hx⟩ := ho
  apply hx
  have h_loc_13721 : ExtendedRiemannHypothesis_1.DiscreteScaleBounds.upper_digits q₁ m (Y o) = fun j => T o j.1 j.2 := upper_digits_combine q₁ m _ _
  rw [h_loc_13721] at hlo_168
  have hlift := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.lift_sub_modulus_mul (q₁ * m) g' (Y o)
  have weierstrass_root_parameters : g.mulVec (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_padic_lift_of_invariant (coefficient_family_condition_1 o)) =
      ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_padic_lift_of_invariant (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (matrix_reduction_of_auxiliary_bounds fun j => T o j.1 j.2) := by
    change g.mulVec (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_padic_lift_of_invariant ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, hlo_168]
  have hsum := mul_vec_basis_expansion b ϖ r ν (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_padic_lift_of_invariant (coefficient_family_condition_1 o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      exists_uniform_adjoint_residual_bound b (Z (x.2, l) o) = ∑ d, (g.mulVec (ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_padic_lift_of_invariant (coefficient_family_condition_1 o))) (x, d) • b d := hsum.symm
  rw [hL, weierstrass_root_parameters]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_padic_lift_of_invariant, Y, zmod_step_val]
  congr 1
  · simp only [com_125.Field.exists_uniform_adjoint_residual_bound, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem one_le_matrix_growth {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ basis_element_size b ϖ := by
  unfold basis_element_size
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|polynomial_matrix b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end DiscreteScaleMatrices

theorem linear_independent_of_local_matrix (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : FlatUltrafilterModel L, w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → characteristic_locus → mem_of_coordinate_extension w.D q₁) (T : characteristic_locus → Fin (r + 1) × ν → mem_of_coordinate_extension w.D m),
      siegel_uniformization_1 (exi_114 (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → characteristic_locus → mem_of_coordinate_extension w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → mem_of_coordinate_extension w.D m) → Fin (r + 1) × ν → 𝓞 L),
        siegel_uniformization_1 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        thi_100 (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.conjugate_integer_family 1 (Z (x.2, l)) o ≠
            w.conjugate_integer_family 1 (X x) o + (q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨NumberFieldMatrices_2.basis_element_size (w₀.is_transcendence_basis_sum_elim 1) ϖ, DiscreteScaleMatrices.one_le_matrix_growth _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : NumberFieldMatrices_2.basis_element_size (w.is_transcendence_basis_sum_elim 1) ϖ = NumberFieldMatrices_2.basis_element_size (w₀.is_transcendence_basis_sum_elim 1) ϖ :=
    congrArg (fun h : com_125.Field.MaskedCoefficientBounds L => NumberFieldMatrices_2.basis_element_size (h.is_transcendence_basis_sum_elim 1) ϖ) hw
  rw [← hC]
  exact DiscreteScaleMatrices.ultrafilter_specialization_estimate (w.is_transcendence_basis_sum_elim 1) ϖ X T hU

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2
