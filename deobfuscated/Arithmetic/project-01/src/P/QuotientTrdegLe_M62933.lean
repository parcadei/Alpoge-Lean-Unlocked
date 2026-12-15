module
public import P.ExistsSubstitutionDifference_M31310
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace WeightedGenerators

variable (P : WeightedGenerators g M)

private theorem relative_polynomial_mem_subalgebra_2 (a : Der_100 g M) : relative_polynomial_of_rank M a ∈ relative_polynomial_subalgebra g M :=
  Subalgebra.mem_map.mpr ⟨theta_constant M a, derivation_matrix_mem M a, rfl⟩

private theorem relative_polynomial_mem_subalgebra (p : MvPolynomial (Der_100 g M) ℤ) :
    eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M) p ∈ relative_polynomial_subalgebra g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (relative_polynomial_mem_subalgebra_2 a)

private theorem standard_monomial_integral (i : P.sta_100) : IsIntegral (relative_polynomial_subalgebra g M) (P.standard_monomial i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨relative_polynomial_of_rank M a, relative_polynomial_mem_subalgebra_2 a⟩ : relative_polynomial_subalgebra g M))
  | inr y =>
    obtain ⟨q, hq, tan_101⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M)).codRestrict (relative_polynomial_subalgebra g M)
      relative_polynomial_mem_subalgebra
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact tan_101

private theorem aeval_standard_monomial_mem_ring (G : MvPolynomial P.sta_100 ℤ) : aeval P.standard_monomial G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem relative_polynomial_subalgebra_le_ring : relative_polynomial_subalgebra g M ≤ P.ring := P.le_adjoin_generators

end WeightedGenerators

theorem WeightedGenerators.trdeg_le_card_grid (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) (P : WeightedGenerators g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (polynomial_grid g) := by
  set S := relative_polynomial_subalgebra g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)) :=
    IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (rational_polynomial_subalgebra g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.relative_polynomial_subalgebra_le_ring).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] relative_polynomial g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (relative_polynomial g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.standard_monomial_integral)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact trace_bound_of_entry_bounds

theorem WeightedGenerators.quotient_trdeg_le (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) (P : WeightedGenerators g M) :
    Algebra.trdeg ℤ (MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) ≤ Fintype.card (polynomial_grid g) := by
  refine (ciSup_le' fun s => ?_).trans (P.trdeg_le_card_grid trace_bound_of_entry_bounds)
  let f : (MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind) →ₐ[ℤ] relative_polynomial g :=
    Ideal.kerLiftAlg (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.sta_100 ℤ ⧸ P.valuation_approximation_of_dedekind := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.aeval_standard_monomial_mem_ring G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end w_arith.AbelianHeights_1
