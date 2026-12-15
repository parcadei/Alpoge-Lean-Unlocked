import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ScaledBallMeanLeIntegral_M52004
import P.ChainOfInjectiveReindexing_M50399
import P.AnalyticActionHypotheses_M12672
import P.ExistsResidueSpecialization_M01399

namespace is_dependent_over_set.IntegralPolynomials_4

open Complex ComplexArithmetic ComplexArithmetic.K int_106 Polynomial Matrix

theorem is_algebraic_mod_prime {q : ℕ} [Fact q.Prime] {R : Subring Alg_100} {F : Type} [Field F] [Algebra (ZMod q) F]
    (ρ : R →+* F) (x : R) : IsAlgebraic (ZMod q) (ρ x) := by
  obtain ⟨p, p0, hp⟩ : IsAlgebraic ℤ (x : Alg_100) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _)
  have h1 : aeval (x : Alg_100) p.primPart = 0 := by
    rw [p.eq_C_content_mul_primPart, map_mul, aeval_C, mul_eq_zero] at hp
    refine hp.resolve_left ?_
    simpa [content_eq_zero_iff] using p0
  have h2 : aeval x p.primPart = 0 := Subtype.val_injective
    ((aeval_algHom_apply R.subtype.toIntAlgHom x _).symm.trans h1)
  refine ⟨p.primPart.map (algebraMap ℤ (ZMod q)), fun k => ?_, ?_⟩
  · have := p.isPrimitive_primPart (q : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (coeff · i) k
      simp only [coeff_map, eq_intCast, coeff_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
    exact (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit this
  · have := aeval_algHom_apply ρ.toIntAlgHom x p.primPart
    rw [h2, map_zero] at this
    rw [aeval_map_algebraMap]
    exact this

theorem exists_preimage_of_integral {q : ℕ} [Fact q.Prime] {F : Type} [Field F] [Algebra (ZMod q) F]
    (e : AnalyticActionHypotheses →+* F) {y : F} (h_loc_19286 : IsIntegral (ZMod q) y) : ∃ x, e x = y := by
  obtain ⟨p, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts (f := Int.castRingHom (ZMod q)) _).2
      (map_surjective _ (ZMod.ringHom_surjective _) _)) (minpoly.monic h_loc_19286)
  have sp : (p.map (Int.castRingHom AnalyticActionHypotheses)).Splits := by
    refine Splits.of_splits_map_of_injective (i := algebraMap AnalyticActionHypotheses Alg_100) Subtype.val_injective
      (IsAlgClosed.splits _) fun a ha => ⟨⟨a, p, h2, ?_⟩, rfl⟩
    have := (mem_roots'.1 ha).2
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      (algebraMap ℤ Alg_100)] at this
  have definable_coordinate_bounds : ((p.map (Int.castRingHom AnalyticActionHypotheses)).map e).IsRoot y := by
    have := minpoly.aeval (ZMod q) y
    rw [← h1, aeval_def, eval₂_map] at this
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      ((algebraMap (ZMod q) F).comp (Int.castRingHom _))]
  have ne := ((h2.map (Int.castRingHom AnalyticActionHypotheses)).map e).ne_zero
  rw [← mem_roots ne, sp.roots_map_of_ne_zero ne, Multiset.mem_map] at definable_coordinate_bounds
  exact definable_coordinate_bounds.imp fun _ h => h.2

theorem exists_alg_closed_valuation_extension {q : ℕ} [Fact q.Prime] (ε : Alg_100 →+* PadicAlgCl q) : ∃ (R : Subring Alg_100) (F : Type)
    (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F q) (ρ : R →+* F) (e : AnalyticActionHypotheses →+* F),
    (∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1) ∧ (∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) ∧ Function.Surjective e := by
  obtain ⟨R, F, _, _, _, ρ, hR, hρ⟩ := PadicSpecialization.exists_alg_closed_valuation_extension ε
  let _ : Algebra (ZMod q) F := ZMod.algebra F q
  let F' := algebraicClosure (ZMod q) F
  have : IsAlgClosed F' := IsAlgClosure.isAlgClosed (ZMod q)
  have : CharP F' q := charP_of_injective_algebraMap (algebraMap (ZMod q) F').injective q
  let ρ' : R →+* F' := ρ.codRestrict F' fun x => mem_algebraicClosure_iff.2 (is_algebraic_mod_prime ρ x)
  let e₀ : AnalyticActionHypotheses →+* R := (algebraMap AnalyticActionHypotheses Alg_100).codRestrict R fun x =>
    (hR _).2 (Int_102.norm_le_one_of_integral_3 (map_isIntegral_int ε x.2))
  exact ⟨R, F', inferInstance, inferInstance, inferInstance, ρ', ρ'.comp e₀, hR,
    fun x => Subtype.ext_iff.trans (hρ x), fun y =>
      exists_preimage_of_integral (q := q) _ (Algebra.IsIntegral.isIntegral y)⟩

section
variable {n : Type}

variable [Fintype n]

end

variable {σ : RingAut ℂ} {M : ℕ}
end is_dependent_over_set.IntegralPolynomials_4
