import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def exists_integral_adjoint_separator : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.exists_integral_adjoint_separator

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.exists_integral_adjoint_separator * fr.s)

open Classical in
def field_range_le_of_ratios_generate : WittCoordinateLift W → (MarkedLabel fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (MarkedLabel fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def source_frame : Frame W := fr.reorder (Equiv.swap 0 1)
def target_frame : Frame W := fr.reorder (Equiv.swap 1 2)

def PeriodGrowthBounds (N : ℕ) (T : WittCoordinateLift W) (n : ℕ) : AddSubgroup (MarkedLabel fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.field_range_le_of_ratios_generate ((N / n) • T))

def H : ℝ := affineHeight_1 fr.lam + 1

end Frame

def derivation_expansion_with_integral_remainder {characteristic_locus : Type*} [Field characteristic_locus] {V : WeierstrassCurve.Affine characteristic_locus} : V.Point → characteristic_locus
  | .zero => 0
  | .some _ y _ => y

def preserves_product_and_polynomial (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance preserves_product_and_polynomial.number_field_weierstrass_extension {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (preserves_product_and_polynomial W) := by
  have : FiniteDimensional K (preserves_product_and_polynomial W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (preserves_product_and_polynomial W)).injective
          to_finiteDimensional := Module.Finite.trans K (preserves_product_and_polynomial W) }

theorem Frame.measurable_event_mem_matrix_space (fr : Frame W) (i : Fin 3) : fr.e i ∈ preserves_product_and_polynomial W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.frame_polynomial_map (fr : Frame W) : preserves_product_and_polynomial W :=
  ⟨fr.lam, div_mem (sub_mem (fr.measurable_event_mem_matrix_space 2) (fr.measurable_event_mem_matrix_space 0)) (sub_mem (fr.measurable_event_mem_matrix_space 1) (fr.measurable_event_mem_matrix_space 0))⟩

def rat_adjoin_element {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def AffineLieMorphism (fr : Frame W) (T : WittCoordinateLift W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.source_frame.s, fr.target_frame.s, definable_exists_of_reindexing (fr.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.field_range_le_of_ratios_generate T), definable_exists_of_reindexing (fr.source_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.source_frame.field_range_le_of_ratios_generate T),
      definable_exists_of_reindexing (fr.target_frame.field_range_le_of_ratios_generate T), derivation_expansion_with_integral_remainder (fr.target_frame.field_range_le_of_ratios_generate T)})) (AlgebraicClosure K)

end Frames

section MarkedSubalgebraFamily

def congruent_at_prime {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.finite_place_absolute_value w 2 = 1 ∧ Core.finite_place_absolute_value w x = 1 ∧ Core.finite_place_absolute_value w (1 - x) = 1 ∧ Core.finite_place_absolute_value w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def IntegralLieBracketBasis (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def IntegralLieBracketBasis.left (ι τ : F →+* L) : F →+* IntegralLieBracketBasis ι τ :=
  ι.codRestrict (IntegralLieBracketBasis ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ IntegralLieBracketBasis ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def IntegralLieBracketBasis.right (ι τ : F →+* L) : F →+* IntegralLieBracketBasis ι τ :=
  τ.codRestrict (IntegralLieBracketBasis ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ IntegralLieBracketBasis ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end MarkedSubalgebraFamily

section MatrixImplicationChain

def SmoothHomogeneousPresentation {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : WittCoordinateLift W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, exists_independent_descent W σ T ∈ AddSubgroup.zmultiples T

def nonempty_frame_of_elliptic_curve : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def period_growth_coeff_mem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (polynomial_ideal_point_set_condition fr.lam (fr.PeriodGrowthBounds N T n)).coeff i ∈ preserves_product_and_polynomial W

def dedekind_weierstrass_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → ∀ fr : Frame W,
      number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def constraint_indicator_product : Prop := period_growth_coeff_mem ∧ dedekind_weierstrass_condition_1

def joint_observable_filtration : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (rat_adjoin_element lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (IntegralLieBracketBasis ι τ)),
          (p : 𝓞 (IntegralLieBracketBasis ι τ)) ∈ w.asIdeal ∧ congruent_at_prime w (IntegralLieBracketBasis.left ι τ lam) (IntegralLieBracketBasis.right ι τ lam) ∧
          ∀ a : F, Core.finite_place_absolute_value w (IntegralLieBracketBasis.left ι τ a) ≤ 1 →
            Core.finite_place_absolute_value w (IntegralLieBracketBasis.right ι τ a - IntegralLieBracketBasis.left ι τ a) < 1)) ∧
    Real.log |(discr (rat_adjoin_element lam) : ℝ)| ≤
      (Module.finrank ℚ (rat_adjoin_element lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (rat_adjoin_element lam)).natAbs.primeFactors, Real.log p

def weierstrass_dedekind_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
    SmoothHomogeneousPresentation W N T → ∀ (fr : Frame W) (coordinate_bilinear_form : ℕ), 1024 ≤ coordinate_bilinear_form →
      affineHeight_1 fr.lam ≤ (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) ^ 9 ∨
        weierstrass_field_constant (rat_adjoin_element fr.frame_polynomial_map) ≤ (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) *
          (2 * (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map +
            (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / coordinate_bilinear_form + (Core.valuation_intertwining_error_le coordinate_bilinear_form : ℝ)))

def binary_cubic_value_1 : Prop := nonempty_frame_of_elliptic_curve → dedekind_weierstrass_condition_1 → weierstrass_dedekind_condition_3 → curve_level_bound_of_weierstrass_height

def dedekind_weierstrass_of_integrality : Prop := curve_level_bound_of_weierstrass_height → weierstrass_parameter_bound_of_scale

end MatrixImplicationChain

end

end residue_matrix_condition_6.F

