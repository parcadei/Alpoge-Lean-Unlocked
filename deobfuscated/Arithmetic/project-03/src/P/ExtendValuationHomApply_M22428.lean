module
public import P.SpecializedSeriesCoefficients_M63656
public import P.ValuationAlgebraMap_M06160

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial KaehlerDifferential IntermediateField valued_polynomial_reduction

section Valuation
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]

private theorem derivation_at_infinite_place (alg : w_arith.V.bombieri_lang_height_hypothesis.absolute_value_bound_condition_2) (matrix_family_regular_at : Derivation ℚ M M)
    {O : ValuationSubring M} (hE : ∀ a : E, algebraMap E M a ∈ O) {τ : M} (hτ : τ ≠ 0)
    (hσ : O.valuation τ⁻¹ < 1) (hD0 : ∀ a : E, matrix_family_regular_at (algebraMap E M a) = 0) (h_loc_13017 : matrix_family_regular_at τ = τ) {m : M}
    (hm : m ∈ O) (halg : IsAlgebraic E⟮τ⟯ m) : O.valuation (τ⁻¹ * matrix_family_regular_at m) < 1 := by
  obtain ⟨h_loc_11587, h_loc_23822, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) m halg
  have exh_100 : w_arith.V.bombieri_lang_height_hypothesis.log_derivative_valuation_condition O False matrix_family_regular_at m := himp False matrix_family_regular_at fun z hz =>
    ⟨(O.valuation_le_one_iff _).2
      (derivation_algebraic_size_bound hE hσ hτ matrix_family_regular_at hD0 h_loc_13017 ((mem_restrictScalars ℚ).1 (h_loc_23822 z hz))),
      False.elim⟩
  by_cases hm0 : m = 0
  · simp [hm0]
  have hd : τ⁻¹ * matrix_family_regular_at m = τ⁻¹ * (matrix_family_regular_at m / m * m) := by rw [div_mul_cancel₀ _ hm0]
  rw [hd, map_mul, map_mul]
  have h1 := exh_100.1
  have h2 := (O.valuation_le_one_iff _).2 hm
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Valuation

section Term
variable {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  {E : Type} [Field E] {M : Type} [Field M] [Algebra E M]

private def extend_valuation_subring_hom (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) : K →+* M :=
  IsFractionRing.lift (g := (ιM : PowerSeries E →+* M).comp φ) fun _ _ h => hinj (hι h)

private theorem extend_valuation_hom_apply (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (f : Q) :
    extend_valuation_subring_hom ιM hι φ hinj (f : K) = ιM (φ f) :=
  IsFractionRing.lift_algebraMap (g := (ιM : PowerSeries E →+* M).comp φ) _ f

private theorem power_series_embedding_of_valuation_subring [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM) {Q : ValuationSubring K} (φ : Q →+* PowerSeries E)
    (hinj : Function.Injective φ)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) (c : F) :
    extend_valuation_subring_hom ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := by
  have key : ∀ c (h : algebraMap F K c ∈ Q),
      extend_valuation_subring_hom ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := fun c h => by
    have := extend_valuation_hom_apply ιM hι φ hinj ⟨_, h⟩
    rw [hc] at this
    exact this.trans (ιM.commutes _)
  rcases Q.mem_or_inv_mem (algebraMap F K c) with h | h
  · exact key c h
  · rw [← map_inv₀] at h
    have := key _ h
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

private theorem power_series_embedding_criterion [CharZero E] [CharZero M] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    (matrix_family_regular_at : Derivation ℚ M M) (h_loc_17611 : ∀ r, matrix_family_regular_at (ιM r) = ιM (power_series_derivation E r)) {Q : ValuationSubring K}
    (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_loc_8926 : 𝓑.t ∈ Q)
    (h_loc_16574 : ∀ f ∈ Q, 𝓑.D f ∈ Q) (has_deriv_at_radial_eval : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, h_loc_16574 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_loc_8926⟩)) (u : K) :
    matrix_family_regular_at (extend_valuation_subring_hom ιM hι φ hinj u) = ιM PowerSeries.X *
      (extend_valuation_subring_hom ιM hι φ hinj (𝓑.D u) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_loc_8926⟩))) := by
  set Ψ := extend_valuation_subring_hom ιM hι φ hinj
  have hQ : ∀ f : Q, matrix_family_regular_at (Ψ (algebraMap Q K f)) = ιM PowerSeries.X *
      (Ψ (𝓑.D (algebraMap Q K f)) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_loc_8926⟩))) :=
      fun f => by
    change matrix_family_regular_at (Ψ (f : K)) = ιM PowerSeries.X * (Ψ ((⟨_, h_loc_16574 f f.2⟩ : Q) : K) * _)
    rw [extend_valuation_hom_apply, extend_valuation_hom_apply, h_loc_17611, euler_derivative_eq_mul, has_deriv_at_radial_eval, map_mul, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) u
  have analytic_polynomial_condition_of_special_linear : algebraMap Q K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h_ne_zero_414 : Ψ (algebraMap Q K b) ≠ 0 := (map_ne_zero Ψ).2 analytic_polynomial_condition_of_special_linear
  rw [map_div₀ Ψ, Derivation.leibniz_div, 𝓑.D.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [hQ a, hQ b]
  field_simp

private theorem power_series_basis_specialization [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_loc_8926 : 𝓑.t ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, h_loc_8926⟩) = 0)
    (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (extend_valuation_subring_hom ιM hι φ hinj u) := by
  set Ψ := extend_valuation_subring_hom ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set A : IntermediateField E M := E⟮τ⟯
  have hτ := transcendental_image_power_series_variable E ιM hι
  have h_loc_14065 : IsAlgebraic A (Ψ 𝓑.t) := by
    obtain ⟨W, h_ne_zero_699, hW⟩ := halg
    let h_loc_7736 : E[X] →+* A := (aeval (AdjoinSimple.gen E τ)).toRingHom
    have hφA : ∀ p, algebraMap A M (h_loc_7736 p) = aeval τ p := fun p => by
      change algebraMap A M (aeval (AdjoinSimple.gen E τ) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have h_inj_48 : Function.Injective h_loc_7736 := fun p p' h => by
      apply transcendental_iff_injective.1 hτ
      have := congrArg (algebraMap A M) h
      rwa [hφA, hφA] at this
    have hcomp : (algebraMap A M).comp h_loc_7736 =
        (ιM : PowerSeries E →+* M).comp Polynomial.coeToPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_
      change algebraMap A M (h_loc_7736 p) = ιM (p : PowerSeries E)
      rw [hφA, map_polynomial_coe_power_series E ιM p]
    refine ⟨W.map h_loc_7736, (Polynomial.map_ne_zero_iff h_inj_48).2 h_ne_zero_699, ?_⟩
    have h0 := congrArg (ιM : PowerSeries E →+* M) hW
    rw [Polynomial.hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h0
    rw [show Ψ 𝓑.t = ιM (φ ⟨_, h_loc_8926⟩) from extend_valuation_hom_apply ιM hι φ hinj ⟨_, h_loc_8926⟩, aeval_def]
    exact h0
  let C : IntermediateField A M := algebraicClosure A M
  have hCE : ∀ e : E, algebraMap E M e ∈ C := fun e => C.algebraMap_mem ⟨_, A.algebraMap_mem e⟩
  have h_le_350 : Ψ 𝓑.t ∈ C := mem_algebraicClosure_iff.2 h_loc_14065
  have h_loc_5678 : ∀ p : F[X], Ψ (aeval 𝓑.t p) ∈ C := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add]; exact C.add_mem hp hp'
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, power_series_embedding_of_valuation_subring ιM hι φ hinj hc]
      exact C.mul_mem (hCE _) (pow_mem h_le_350 n)
  have hCF : ∀ r : F⟮𝓑.t⟯, Ψ (algebraMap F⟮𝓑.t⟯ K r) ∈ C := fun r => by
    obtain ⟨p, p', hr⟩ := (IntermediateField.mem_adjoin_simple_iff (F := F) _).1 r.2
    change Ψ (r : K) ∈ C
    rw [hr, map_div₀]
    exact C.div_mem (h_loc_5678 p) (h_loc_5678 p')
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) u
  let h_le_2535 : F⟮𝓑.t⟯ →+* C := (Ψ.comp (algebraMap F⟮𝓑.t⟯ K)).codRestrict C hCF
  have h_loc_20016 : IsAlgebraic C (Ψ u) := by
    refine ⟨p.map h_le_2535, (Polynomial.map_ne_zero_iff h_le_2535.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap C M).comp h_le_2535 = Ψ.comp (algebraMap F⟮𝓑.t⟯ K) := rfl
    rw [this, ← Polynomial.hom_eval₂, ← aeval_def, hpu, map_zero]
  exact h_loc_20016.restrictScalars A

private theorem compatible_derivation_extension [CharZero E] [CharZero M] [IsAlgClosed M] [Algebra F E]
    (alg : w_arith.V.bombieri_lang_height_hypothesis.absolute_value_bound_condition_2) (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    (matrix_family_regular_at : Derivation ℚ M M) (h_loc_17611 : ∀ r, matrix_family_regular_at (ιM r) = ιM (power_series_derivation E r)) {O : ValuationSubring M}
    (h_mem_1567 : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_loc_8926 : 𝓑.t ∈ Q)
    (h_loc_16574 : ∀ f ∈ Q, 𝓑.D f ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (has_deriv_at_radial_eval : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, h_loc_16574 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_loc_8926⟩))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, h_loc_8926⟩) = 0)
    {s : K} (h_le_313 : s ∈ Q) (hreg : plane_parametrization_condition F 𝓑.t s) :
    O.valuation (ιM (φ ⟨s, h_le_313⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_loc_8926⟩))) < 1 := by
  set Ψ := extend_valuation_subring_hom ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set w := ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_loc_8926⟩))
  have h_le_4907 : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hι (h.trans (map_zero ιM).symm))
  have hD : ∀ r, matrix_family_regular_at (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [h_loc_17611, euler_derivative_eq_mul, map_mul]
  have hD0 : ∀ a : E, matrix_family_regular_at (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have h_loc_13017 : matrix_family_regular_at τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  have h_loc_18716 : ∀ u : K, Ψ u ∈ O → O.valuation (Ψ (𝓑.D u) * w) < 1 := fun u hu => by
    have h := derivation_at_infinite_place alg matrix_family_regular_at h_mem_1567 h_le_4907 hσ hD0 h_loc_13017 hu
      (power_series_basis_specialization 𝓑 ιM hι φ hinj h_loc_8926 hc halg u)
    rwa [power_series_embedding_criterion 𝓑 ιM hι matrix_family_regular_at h_loc_17611 φ hinj h_loc_8926 h_loc_16574 has_deriv_at_radial_eval u, ← mul_assoc,
      inv_mul_cancel₀ h_le_4907, one_mul] at h
  have hk : ∀ c : F, algebraMap F K c ∈ O.comap Ψ := fun c => by
    rw [ValuationSubring.mem_comap, power_series_embedding_of_valuation_subring ιM hι φ hinj hc]
    exact h_mem_1567 _
  simp only [plane_parametrization_condition, joint_arithmetic_bounds, Submodule.mem_iInf] at hreg
  have hlo_136 := hreg (O.comap Ψ) hk
  let lam : Ω[K⁄F] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have homogeneous_pred : lam (s • KaehlerDifferential.D F K 𝓑.t) = s := by simp [lam, 𝓑.derivation_eq]
  have h_loc_5081 : Ψ s = ιM (φ ⟨s, h_le_313⟩) := extend_valuation_hom_apply ιM hι φ hinj ⟨s, h_le_313⟩
  suffices h : ∀ ω ∈ Submodule.span F
      {r | ∃ c ∈ O.comap Ψ, ∃ u ∈ O.comap Ψ, r = c • KaehlerDifferential.D F K u},
      O.valuation (Ψ (lam ω) * w) < 1 by
    have := h _ hlo_136
    rwa [homogeneous_pred, h_loc_5081, ← map_mul] at this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc', u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D F K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, map_mul Ψ, mul_assoc, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc')
    calc _ ≤ 1 * O.valuation (Ψ (𝓑.D u) * w) := by gcongr
      _ < 1 := by simpa using h_loc_18716 u (ValuationSubring.mem_comap.1 hu)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, add_mul]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul Ψ, mul_assoc, map_mul]
    have h1 : O.valuation (Ψ (algebraMap F K c)) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
    calc _ ≤ 1 * O.valuation (Ψ (lam z) * w) := by gcongr
      _ < 1 := by simpa using hz

end Term

theorem valued_field_criterion_1 : number_field_valuation_condition_7 := by
  intro alg F K _ _ _ _ 𝓑 E _ _ _ _ q ψ v ht hs hD eval2_smul_of_is_homogeneous hc has_deriv_at_radial_eval hinj halg hsum
  obtain ⟨M, _, _, _, _, ιM, matrix_family_regular_at, hι, h_loc_17611⟩ := exists_differential_field_embedding E
  obtain ⟨O, h_mem_1567, hσ⟩ := exists_valuation_subring_at_infinity (transcendental_image_power_series_variable E ιM hι)
  funext b
  change v b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (ψ j ⟨_, hs j b⟩ *
      PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩))) < 1 := by
    intro j
    by_cases hw : PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = 0
    · simp [hw]
    · exact compatible_derivation_extension 𝓑 alg ιM hι matrix_family_regular_at h_loc_17611 h_mem_1567 hσ (ψ j) (hinj j hw) (ht j) (hD j) (hc j)
        (has_deriv_at_radial_eval j) (halg j) (hs j b) (eval2_smul_of_is_homogeneous b)
  have hlt : O.valuation (ιM (PowerSeries.C (v b))) < 1 := by
    rw [← hsum b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (v b)) = algebraMap E M (v b) := ιM.commutes (v b)
  rw [hC, valuation_algebra_map_1 h_mem_1567 hb] at hlt
  exact lt_irrefl _ hlt

end Corollaries_1.Curves_1
