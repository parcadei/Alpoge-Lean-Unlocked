module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.ExistsCountableCompatibleExtension_M38419

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open MvPolynomial w_arith.V.EffectiveForm_1

variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem exists_chart_denominator_outside_prime (W : ι → Ω) (x : ι → E) (hWx : is_specialization_over E W x) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A), (∀ i, φ ⟨W i, hW i⟩ = x i) ∧
      (∀ a : A, φ a ≠ 0 → IsUnit a) ∧
      ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
        φ a * aeval x s = aeval x t := by
  classical
  let witt_period_evaluation : MvPolynomial ι E →ₐ[E] E := aeval x
  let witt_polynomial_eval : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker witt_period_evaluation.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (witt_period_evaluation s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_le_4685 : ∀ s : P.primeCompl, IsUnit (witt_polynomial_eval s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let has_lift : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_le_4685
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_le_8808 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      has_lift (IsLocalization.mk' Lp t s) = v ↔ witt_polynomial_eval t = witt_polynomial_eval s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have h_le_2154 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ witt_period_evaluation t = witt_period_evaluation s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let A : Subalgebra E Ω := has_lift.range
  let rr : Lp →+* A := (has_lift.rangeRestrict : Lp →+* A)
  have h_loc_5812 : Function.Surjective rr := has_lift.rangeRestrict_surjective
  let h_loc_20124 : Lp →+* E := lx
  have exists_det_difference_representation : RingHom.ker rr ≤ RingHom.ker h_loc_20124 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : has_lift (IsLocalization.mk' Lp t s) = 0 := congrArg Subtype.val hz
    rw [h_le_8808, mul_zero] at h0
    exact (h_le_2154 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let h_loc_19915 : A →+* E := rr.liftOfSurjective h_loc_5812 ⟨h_loc_20124, exists_det_difference_representation⟩
  have h_mem_219 : ∀ z, h_loc_19915 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_loc_5812 ⟨h_loc_20124, exists_det_difference_representation⟩ z
  have h_loc_6245 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = witt_polynomial_eval p := fun p => IsLocalization.lift_eq _ _
  have h_loc_12496 : ∀ p, h_loc_19915 (rr (algebraMap _ Lp p)) = witt_period_evaluation p := fun p => (h_mem_219 _).trans (IsLocalization.lift_eq _ _)
  have hcomm : ∀ e : E, h_loc_19915 (algebraMap E A e) = e := fun e => by
    have h : algebraMap E A e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_loc_6245]; simp [witt_polynomial_eval])
    rw [h, h_loc_12496]
    simp [witt_period_evaluation]
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[E] E, ∀ z, φ z = h_loc_19915 z := ⟨{ toRingHom := h_loc_19915, commutes' := hcomm }, fun _ => rfl⟩
  have hW : ∀ i, W i ∈ A := fun i => by rw [← show (rr (algebraMap _ Lp (X i)) : Ω) = W i by rw [h_loc_6245]; simp [witt_polynomial_eval]]; exact (rr _).2
  refine ⟨A, φ, hW, fun i => ?_, fun a ha => ?_, fun a => ?_⟩
  · have e : (⟨W i, hW i⟩ : A) = rr (algebraMap _ Lp (X i)) := Subtype.ext (by rw [h_loc_6245]; simp [witt_polynomial_eval])
    rw [hφ, e, h_loc_12496]
    simp [witt_period_evaluation]
  · obtain ⟨y, rfl⟩ := h_loc_5812 a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hφ, h_mem_219] at ha
    have ht : t ∈ P.primeCompl := fun ht =>
      ha ((h_le_2154 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  · obtain ⟨y, rfl⟩ := h_loc_5812 a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    refine ⟨t, s, s.2 ∘ fun h => RingHom.mem_ker.2 h, ?_, ?_⟩
    · have h := (h_le_8808 t s (has_lift (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm
    · rw [hφ, h_mem_219]
      have h := (h_le_2154 t s (lx (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm

theorem local_presentation_of_projective_valuation [CharZero E] {e : ℕ} {T : Finset ι} {W : ι → Ω} {x : ι → E} (h : projective_valuation_matrix_condition e W T x)
    (hind : AlgebraicIndependent E fun t : T => W t) {A : Subalgebra E Ω} (φ : A →ₐ[E] E)
    (hloc : ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
      φ a * aeval x s = aeval x t) (a : A) (hsize : Alg_102 e (fun t : T => W t) (a : Ω)) (h0 : (a : Ω) ≠ 0) :
    φ a ≠ 0 := by
  obtain ⟨t, s, hs, hW, hx⟩ := hloc a
  have ht := h.rational_eval_of_projective_valuation hind t s hs hW hsize h0
  intro hφ
  rw [hφ, zero_mul] at hx
  exact ht hx.symm

theorem formally_etale_derivation_extension [IsAlgClosed E] {ν : Type} (A : Subalgebra E Ω) (φ : A →ₐ[E] E)
    (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (η : ν → Ω) (R : ν → Polynomial A)
    (hR : ∀ l, (R l).eval₂ (algebraMap A Ω) (η l) = 0) (hlead : ∀ l, φ (R l).leadingCoeff ≠ 0) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'),
      ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  classical
  have hint : ∀ l, IsIntegral A (η l) := by
    intro l
    obtain ⟨u, hu⟩ := hunit _ (hlead l)
    refine ⟨Polynomial.C (↑u⁻¹ : A) * R l,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, hR l, mul_zero]
  let S' : Subalgebra A Ω := Algebra.adjoin A (Set.range η)
  have hS' : ∀ y : S', IsIntegral A (y : Ω) := fun y =>
    (mem_integralClosure_iff A Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff A Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := Corollaries_1.LogCotangent_1.integral_specialization.exists_countable_compatible_extension (R := A) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) φ.toRingHom
    (by simp)
  let A' : Subalgebra E Ω := S'.restrictScalars E
  have hA : A ≤ A' := fun a ha => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem ⟨a, ha⟩)
  let f : A' →+* S' := RingHom.codRestrict (A'.val : A' →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have period_pairing_add_left_1 : ∀ a : A, f ⟨a, hA a.2⟩ = algebraMap A S' a := fun a => Subtype.ext rfl
  have h_loc_7442 : ∀ a : A, ψ (algebraMap A S' a) = φ a := fun a => RingHom.congr_fun hψ a
  let φ' : A' →ₐ[E] E :=
    { toRingHom := ψ.comp f
      commutes' := fun e => by
        have h : f (algebraMap E A' e) = algebraMap A S' (algebraMap E A e) := Subtype.ext rfl
        change ψ (f _) = e
        rw [h, h_loc_7442, φ.commutes]
        rfl }
  refine ⟨A', hA, φ', fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩), fun a => ?_⟩
  change ψ (f _) = φ a
  rw [period_pairing_add_left_1, h_loc_7442]

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
