module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace lifted_basis_of_integral_valuation_presentation

variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def bounded_adjoin_representation (ω : Ω[F⁄base_field]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D base_field F (T i)

variable {v T}

theorem bounded_adjoin_zero : bounded_adjoin_representation v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem bounded_adjoin_representation.add {ω ω' : Ω[F⁄base_field]} (h : bounded_adjoin_representation v T ω) (h' : bounded_adjoin_representation v T ω') : bounded_adjoin_representation v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem bounded_adjoin_representation.smul {ω : Ω[F⁄base_field]} (h : bounded_adjoin_representation v T ω) {c : F} (hc : v c ≤ 1) : bounded_adjoin_representation v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem bounded_adjoin_representation.exi_106 {ω : Ω[F⁄base_field]} (h : bounded_adjoin_representation v T ω) : bounded_adjoin_representation v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem bounded_adjoin_sum {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄base_field]} (h : ∀ i ∈ s, bounded_adjoin_representation v T (ω i)) :
    bounded_adjoin_representation v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => bounded_adjoin_representation.add) bounded_adjoin_zero h

variable (v T) in
def valuation_subring_as_subring : Subring F where
  carrier := {f | v f ≤ 1 ∧ bounded_adjoin_representation v T (D base_field F f)}
  zero_mem' := ⟨by simp, by simpa using bounded_adjoin_zero⟩
  one_mem' := ⟨by simp, by simpa using bounded_adjoin_zero⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.exi_106⟩

theorem valuation_condition_iff_bounded_derivative {f : F} : f ∈ valuation_subring_as_subring v T ↔ v f ≤ 1 ∧ bounded_adjoin_representation v T (D base_field F f) := Iff.rfl

theorem mem_of_mul_mem_residue_ne_zero {f b : F} (hf : v f ≤ 1) (hb : b ∈ valuation_subring_as_subring v T) (hb1 : v b = 1)
    (hfb : f * b ∈ valuation_subring_as_subring v T) : f ∈ valuation_subring_as_subring v T := by
  refine ⟨hf, ?_⟩
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D base_field F f = b⁻¹ • (D base_field F (f * b) - f • D base_field F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).exi_106).smul (by rw [map_inv₀, hb1, inv_one])

theorem generator_mem_valuation_algebra {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ valuation_subring_as_subring v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem algebra_map_mem_of_generator_mem {c : base_field} (h : v (algebraMap base_field F c) ≤ 1) : algebraMap base_field F c ∈ valuation_subring_as_subring v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact bounded_adjoin_zero⟩

theorem aeval_mem_of_integral_coeffs {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ valuation_subring_as_subring v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ valuation_subring_as_subring v T) : aeval y p ∈ valuation_subring_as_subring v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem aeval_mem_valuation_ring_3 {P : MvPolynomial (Fin g) base_field} (hT : ∀ i, T i ∈ valuation_subring_as_subring v T)
    (hP : ∀ d, algebraMap base_field F (P.coeff d) ∈ valuation_subring_as_subring v T) : MvPolynomial.aeval T P ∈ valuation_subring_as_subring v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem kaehler_differential_eval (p : F[X]) (y : F) : D base_field F (p.eval y) =
    (p.derivative.eval y) • D base_field F y + p.sum fun i c => y ^ i • D base_field F c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_smul, Polynomial.sum_add_index]
    · abel
    · intro i
      simp
    · intro i a b
      rw [map_add, smul_add]
  | monomial n c =>
    rw [eval_monomial, derivative_monomial, eval_monomial, Polynomial.sum_monomial_index]
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      congr 1
      simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc]
    · simp

theorem exists_integral_fraction_presentation {s : AbsoluteValueExtensionPoint} (mat_106 : LocallyScaledValuation s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) base_field, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin base_field (Set.range T) = ⊤) (hG : IntegralValuationPresentation s.v v T) : IntegralDifferentialBasis v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra eva_108
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 eva_108
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ valuation_subring_as_subring v T := fun i => generator_mem_valuation_algebra (hmem i)
    have hc : ∀ c : base_field, s.v c ≤ 1 → algebraMap base_field F c ∈ valuation_subring_as_subring v T := fun c hc =>
      algebra_map_mem_of_generator_mem (by rw [mat_106.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := aeval_mem_valuation_ring_3 hT fun d => hc _ (hab d).2
    have ha := aeval_mem_valuation_ring_3 hT fun d => hc _ (hab d).1
    exact (mem_of_mul_mem_residue_ne_zero hx hb hb1 (hxb ▸ ha)).2

theorem valuation_presentation_of_univariate_fractions {E : Type} [Field E] [Algebra base_field E] [Algebra E F] [IsScalarTower base_field E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : OpenFlagRestriction E v y) (hT : IntegralDifferentialBasis (v.comap (algebraMap E F)) T) : IntegralDifferentialBasis v (algebraMap E F ∘ T) := by
  obtain ⟨h_loc_2761, h_loc_23865, hcoeff, has_deriv_at_radial_eval⟩ := hy
  set S := valuation_subring_as_subring v (algebraMap E F ∘ T)
  have h_loc_16179 : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map base_field base_field E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h_monic_17 := minpoly.monic h_loc_2761
    have hn := minpoly.natDegree_pos h_loc_2761
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, h_monic_17.coeff_natDegree, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    have h2 : v (y ^ (minpoly E y).natDegree) ≤ v y ^ ((minpoly E y).natDegree - 1) := by
      rw [h1, Valuation.map_neg]
      refine v.map_sum_le fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hi' : i ≤ (minpoly E y).natDegree - 1 := by
        have := Finset.mem_range.1 hi
        omega
      calc v (algebraMap E F ((minpoly E y).coeff i)) * v y ^ i ≤ 1 * v y ^ ((minpoly E y).natDegree - 1) :=
            mul_le_mul' (hcoeff i) (pow_le_pow_right₀ hlt.le hi')
        _ = _ := one_mul _
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  have hlo_117 : bounded_adjoin_representation v (algebraMap E F ∘ T) (D base_field F y) := by
    have h := kaehler_differential_eval ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at has_deriv_at_radial_eval
      simp at has_deriv_at_radial_eval
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have h_loc_16226 : D base_field F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D base_field F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [h_loc_16226]
    refine bounded_adjoin_representation.smul (bounded_adjoin_representation.exi_106 ?_) (by rw [map_inv₀, has_deriv_at_radial_eval, inv_one])
    rw [Polynomial.sum_def]
    refine bounded_adjoin_sum _ fun i _ => ?_
    rw [coeff_map]
    exact (h_loc_16179 _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, hlo_117⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom base_field E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional h_loc_2761
      rw [h_loc_23865] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin base_field (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom base_field E F) =
        IntermediateField.adjoin base_field (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom base_field E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := aeval_mem_of_integral_coeffs hyS fun i => h_loc_16179 _ (hab i).2
    have ha := aeval_mem_of_integral_coeffs hyS fun i => h_loc_16179 _ (hab i).1
    exact (mem_of_mul_mem_residue_ne_zero hx hb hb1 (hxb ▸ ha)).2

end lifted_basis_of_integral_valuation_presentation

public theorem integral_presentation_condition : presentation_hypothesis := by
  intro _ h_le_822 h_loc_7162 h_loc_5202
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T mat_106 hy hT
    exact lifted_basis_of_integral_valuation_presentation.valuation_presentation_of_univariate_fractions (h_loc_5202 E F s v y mat_106 hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨mat_106, hrep⟩ := h_loc_7162 base_field F g T s s.v v (h_le_822 s).1 htop hG
    exact lifted_basis_of_integral_valuation_presentation.exists_integral_fraction_presentation mat_106 hrep htop hG

end w_arith.AbelianHeights_1.Dual
