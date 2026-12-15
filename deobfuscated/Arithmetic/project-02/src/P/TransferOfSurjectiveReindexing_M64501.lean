import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtension_12
open has_bounded_polynomial_representation.V Polynomial TensorProduct SmoothCurve_1
open scoped Classical

variable {E E' M M' : Type} [Field E] [Field E'] [Field M] [Field M'] [Algebra E M] [Algebra E' M']
  (e : E ≃+* E') (e' : M ≃+* M') (h : ∀ a, e' (algebraMap E M a) = algebraMap E' M' (e a))

theorem valuation_rat_lt_one (O : ValuationSubring M') (y : M) :
    (O.comap e'.toRingHom).valuation y < 1 ↔ O.valuation (e' y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or]
  simp

theorem transfer_of_surjective_reindexing (O : ValuationSubring M') (y : M) (hy : O.valuation (e' y) = 1) :
    (O.comap e'.toRingHom).valuation y = 1 :=
  le_antisymm (((O.comap e'.toRingHom).valuation_le_one_iff y).2 ((O.valuation_le_one_iff (e' y)).1 hy.le))
    (not_lt.1 fun a => ((valuation_rat_lt_one e' O y).1 a).ne hy)

include h

theorem symm_algebra_map (a : E') : e'.symm (algebraMap E' M' a) = algebraMap E M (e.symm a) := by
  rw [e'.symm_apply_eq, h, e.apply_symm_apply]

theorem map_gen {s : Set M} {t : Set M'} (hs : ∀ y ∈ s, e' y ∈ t) {y : M} (hy : y ∈ gen (⊤ : Subring E) s) :
    e' y ∈ gen (⊤ : Subring E') t :=
  (gen_mono_of_span_le (C := (gen (⊤ : Subring E') t).comap e'.toRingHom)).2
    ⟨fun a _ => show e' _ ∈ gen ⊤ t from h a ▸ algebra_map_mem_gen_1 (Subring.mem_top _), fun y a => coordinate_mem_generated_field (hs y a)⟩ hy

theorem approximation_preserved_by_equiv {φ y : M} (hy : y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring E) φ) : e' y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring E') (e' φ) :=
  IsIntegral.map_of_comp_eq (R := gen (⊤ : Subring E) {φ}) (T := gen (⊤ : Subring E') {e' φ})
    (e'.toRingHom.restrict _ _ fun _ a => map_gen e e' h (by simp) a) e'.toRingHom rfl hy

def transport_valuation (P : PadicComplexValuation E M) : PadicComplexValuation E' M' := ⟨P.1.comap e'.symm.toRingHom, P.2.1.comp e'.symm.surjective, fun a a0 =>
  (congrArg P.1 (symm_algebra_map e e' h a)).trans (P.2.2 _ (by simpa using a0))⟩

theorem transport_valuation_apply (P : PadicComplexValuation E M) (y : M) : (transport_valuation e e' h P).1 (e' y) = P.1 y := congrArg P.1 (e'.symm_apply_apply y)

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : ApproximateRootTranslations K L m} {R : Subring K} {Q : Fin m → PadicComplexValuation K L}

theorem eventually_siegel_family_estimate {P : Set (ValuationSubring M)} {P' : Set (ValuationSubring M')} (Φ : DifferentialMatrixModel Δ R Q E P)
    (hP : ∀ O, O ∈ P' ↔ O.comap e'.toRingHom ∈ P) : Nonempty (DifferentialMatrixModel Δ R Q E' P') := by
  have hφ : ∀ b : Bool, e' (if b then Φ.x⁻¹ else Φ.x) = if b then (e' Φ.x)⁻¹ else e' Φ.x := fun b => by
    cases b <;> simp
  refine ⟨⟨e.toRingHom.comp Φ.ψ, fun b => e'.toRingHom.comp (Φ.χ b), e' Φ.x, fun a => Φ.tr ?_, fun b a => ?_,
    fun y y' n a => ?_, fun b => ?_, fun b => ?_, fun b c hc u a O hu ha hO hx wed_100 => ?_⟩⟩
  · exact (isAlgebraic_ringHom_iff_of_comp_eq e e'.toRingHom e'.injective (RingHom.ext fun a => (h a).symm)).1 a
  · simp [Φ.const, h]
  · simp [Φ.overlap y y' n a]
  · ext y
    obtain ⟨y, rfl⟩ := e'.surjective y
    rw [← hφ]
    refine ⟨fun a => approximation_preserved_by_equiv e e' h ?_, fun a => map_gen e e' h (s := Set.range (Φ.χ b)) (by simp) ?_⟩
    · rw [← Φ.range]
      simpa using map_gen e.symm e'.symm (symm_algebra_map e e' h) (t := Set.range (Φ.χ b))
        (by rintro _ ⟨z, rfl⟩; exact ⟨z, (e'.symm_apply_apply _).symm⟩) a
    · rw [Φ.range]
      simpa using approximation_preserved_by_equiv e.symm e'.symm (symm_algebra_map e e' h) a
  · intro Λ hΛ
    let := Φ.ψ.toAlgebra
    let := (e.toRingHom.comp Φ.ψ).toAlgebra
    let τ := Algebra.TensorProduct.congr (R := R) (S := R) ({ e with commutes' := fun _ => rfl } : E ≃ₐ[R] E')
      (AlgEquiv.refl (R := R) (A₁ := Δ.ring R b))
    have := Φ.inj b ((e'.symm.toRingHom.comp Λ).comp τ.toRingEquiv.toRingHom) fun a y => by
      change e'.symm (Λ (e a ⊗ₜ y)) = _
      rw [hΛ, map_mul, symm_algebra_map e e' h]; simp
    exact Function.Injective.of_comp_right (Function.Injective.of_comp (f := e'.symm) this) τ.surjective
  · rw [hP, ← Φ.marks b c hc u a _ hu ha (fun a => show e' _ ∈ O from h a ▸ hO _) (show e' _ ∈ O from hφ b ▸ hx)
      (transfer_of_surjective_reindexing e' O _ wed_100), valuation_rat_lt_one]
    rfl

end w_arith.UniformTestBounds.ValuationExtension_12
