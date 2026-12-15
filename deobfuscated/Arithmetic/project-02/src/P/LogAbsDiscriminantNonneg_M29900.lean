import P.ValuationPatchFiberLowerBound_M45712
import P.PolynomialCoefficientCondition_M72967
import P.IsDedekindOrder_M64888

noncomputable section

namespace w_arith.EffectiveForm_1

open Module NumberField IsDedekindDomain SmoothCurve_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.SchemeSetting_1

def bounded_irreducible_curve_presentation (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) S (a : ℝ), 2 ≤ C.prime_matrix_condition_of_siegel_geometry →
  C.uniform_mordell_bound_1 S → finrank ℚ F * A (C.prime_matrix_condition_of_siegel_geometry + finrank ℚ F) ≤ a → ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
    Irreducible G ∧ QuadraticAlgebraPresentation (8 * C.prime_matrix_condition_of_siegel_geometry - 8) z G ∧ bivariate_height_1 G ≤ bound S a a a

theorem bounded_irreducible_curve_presentation.mono {A : ℕ → ℕ} (c : Computable A) (h : bounded_irreducible_curve_presentation A) :
    ∃ B, Computable B ∧ Monotone B ∧ bounded_irreducible_curve_presentation B := by
  obtain ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, le⟩ := SublatticeShiftAndTailConditions.bounded_sum_of_computable c
  refine ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, fun F _ _ C S a two good ha => h F C S a two good (le_trans ?_ ha)⟩
  have : A (C.prime_matrix_condition_of_siegel_geometry + finrank ℚ F) ≤ B (C.prime_matrix_condition_of_siegel_geometry + finrank ℚ F) := le _
  gcongr

theorem bounded_irreducible_curve_presentation.effective_polynomial_bound_of_computable {A : ℕ → ℕ} (c : Computable A) (h : bounded_irreducible_curve_presentation A) : quadratic_presentation_height_bound := by
  obtain ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, h⟩ := h.mono c
  have span_pow_le_derivation_filtration := SublatticeShiftAndTailConditions.bounded_sum_of_computable coordinate_transform
  refine ⟨fun p => 8 * p.1 - 8, fun p => p.2 * B (p.1 + p.2), by fun_prop, by fun_prop, fun g d two =>
    ⟨_, _, rfl, rfl, fun F _ _ C S deg gen good => ?_⟩⟩
  subst gen
  obtain ⟨z, G, -, h1, h2⟩ := h F C S (d * B (C.prime_matrix_condition_of_siegel_geometry + d)) two good (by
    have := mul_pair_indexed_matrix_apply (Nat.add_le_add_left deg C.prime_matrix_condition_of_siegel_geometry)
    gcongr)
  exact ⟨z, G, h1, h2⟩

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_discriminant_nonneg_1 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem finsum_le_finsum_of_finite_predicate {ι : Type} {P : ι → Prop} (h : {l | P l}.Finite) {f g : ι → ℝ} (le : ∀ l, f l ≤ g l) :
    ∑ᶠ (l) (_ : P l), f l ≤ ∑ᶠ (l) (_ : P l), g l :=
  ((finsum_mem_eq_finite_toFinset_sum f h).trans_le (Finset.sum_le_sum fun l _ => le l)).trans_eq
    (finsum_mem_eq_finite_toFinset_sum g h).symm

theorem height_one_ideal_condition_mono {g d : ℕ} {ε ε' A : ℝ} (le : ε ≤ ε') (h : bogomolov_miyaoka_yau_bound g d ε A) : bogomolov_miyaoka_yau_bound g d ε' A := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  obtain ⟨fin, h₁, h₂, h₃, h₄⟩ := h F E C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  have D : 0 ≤ Δ := e₃ ▸ log_abs_discriminant_nonneg_1
  have n (l) : 0 ≤ N l := e₄ l ▸ Real.log_natCast_nonneg _
  have a : 0 ≤ ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * exists_fixed_tripotent_of_idempotent C l)).toNat * N l :=
    finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) (n l)
  have b : 0 ≤ ∑ᶠ (l) (_ : exists_fixed_tripotent_of_idempotent C l ≠ 0), N l := finsum_nonneg fun l => finsum_nonneg fun _ => n l
  refine ⟨fin, h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans ?_, h₄.trans ?_⟩ <;>
    exact add_le_add (add_le_add (by gcongr) (finsum_le_finsum_of_finite_predicate fin fun l => by have := n l; gcongr)) le_rfl

theorem coefficient_condition_of_polynomial_system (s : bmy_bound_of_dedekind_height) (f : finite_support_and_local_vanishing) (h : residue_model_polynomial_vector_condition) : polynomial_coefficient_condition_15 := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g d n ε two le => height_one_ideal_condition_mono le (s f g d _ _ two fun F _ _ C Δ N deg gen e e' => ?_)⟩
  obtain rfl : N = _ := funext e'
  subst e
  have := h g d n F C two deg gen
  exact ⟨this.nodal, this.OverField_1, this.wronskian_bounds_of_group_data, this.ideal_norm_of_number_field_data⟩

theorem bogomolov_miyaoka_yau_of_field_estimates (e : valuation_patch_fiber_lower_bound) (f : finite_support_and_local_vanishing) (h : computable_log_norm_sum_bound) {A : ℕ → ℕ} (c : Computable A)
    (p : bounded_irreducible_curve_presentation A) : bogomolov_miyaoka_yau_condition_2 := by
  obtain ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, p⟩ := p.mono c
  obtain ⟨A, c, h⟩ := h
  refine ⟨fun q => (q.2 * B (q.1 + q.2) + 1) * (A q + 1), Primrec.nat_mul.to_comp.comp (Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp Computable.snd (coordinate_transform.comp (Primrec.nat_add.to_comp.comp Computable.fst
      Computable.snd)))) (Computable.succ.comp c), fun g d m F _ _ C two deg gen hm exists_rational_intertwiner_of_weight_vanishing => ?_⟩
  have e1 : exists_fixed_tripotent_of_idempotent C = filtration_data_of_injective_cast C := funext fun l => (e F C l).1.symm
  rw [e1] at exists_rational_intertwiner_of_weight_vanishing ⊢
  have fin := (f F C).1
  have h := h g d m F C two deg gen hm fun l hl => ((e F C l).2.2.1 m).2 (exists_rational_intertwiner_of_weight_vanishing l hl)
  have D := log_abs_discriminant_nonneg_1 (F := F)
  have a0 : (0 : ℝ) ≤ A (g, d) := Nat.cast_nonneg _
  have exi_122 : (0 : ℝ) ≤ d * B (g + d) := by positivity
  subst gen
  obtain ⟨z, G, h0, h1, h2⟩ := p F C fin.toFinset (d * B (C.prime_matrix_condition_of_siegel_geometry + d)) two
    (fun l hl => ((f F C).2 l).1 (by_contra fun hb => hl (fin.mem_toFinset.2 hb))) (by
      have := mul_pair_indexed_matrix_apply (Nat.add_le_add_left deg C.prime_matrix_condition_of_siegel_geometry)
      gcongr)
  refine ⟨fin, h.trans ?_, z, G, h0, h1, h2.trans ?_⟩
  · push_cast
    gcongr
    nlinarith [mul_nonneg a0 exi_122]
  · have := mul_le_mul_of_nonneg_left ((finsum_mem_eq_finite_toFinset_sum _ fin).symm.trans_le h) exi_122
    unfold bound
    push_cast
    nlinarith [mul_nonneg a0 D]

end w_arith.EffectiveForm_1
