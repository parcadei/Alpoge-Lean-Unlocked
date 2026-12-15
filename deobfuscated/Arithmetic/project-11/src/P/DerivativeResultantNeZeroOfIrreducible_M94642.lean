import P.Value_M61093

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

theorem derivative_resultant_ne_zero_of_irreducible [CharZero F] {G : (OrthogonalTripotentDecomposition F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : exists_residue_specialization G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (OrthogonalTripotentDecomposition L)
  set φ : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition L := MvPolynomial.map (algebraMap F L)
  have h_loc_2392 : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : OrthogonalTripotentDecomposition F →+* K := (algebraMap (OrthogonalTripotentDecomposition L) K).comp φ
  have h_inj_64 : Function.Injective ψ := (IsFractionRing.injective (OrthogonalTripotentDecomposition L) K).comp h_loc_2392
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (h_inj_64.comp (MvPolynomial.C_injective _ _))
  have is_unit_of_matrix_base_change : G.map ψ = (lift L G).map (algebraMap (OrthogonalTripotentDecomposition L) K) := by
    rw [lift, Polynomial.map_map]
  have h_irred_41 : Irreducible (G.map ψ) := by
    rw [is_unit_of_matrix_base_change]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible h_irred_41
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective h_inj_64 G,
      ← Polynomial.natDegree_map_eq_of_injective h_inj_64 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have exists_weighted_homogeneous_monic_relation : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl exists_weighted_homogeneous_monic_relation)
  have uniform_intermediate_valuation_condition_1 : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (OrthogonalTripotentDecomposition F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (OrthogonalTripotentDecomposition F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (OrthogonalTripotentDecomposition F)) uniform_intermediate_valuation_condition_1
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
