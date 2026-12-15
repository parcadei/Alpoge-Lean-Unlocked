module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.BinaryValues_1
namespace has_bounded_algebraic_relation.IntegralPolynomialRelations

open MvPolynomial
open scoped Polynomial

def binary_to_iterated_polynomial : BinaryPolynomial_1 →ₐ[ℚ] ℚ[X][X] := aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def iterated_to_binary_polynomial : ℚ[X][X] →ₐ[ℚ] BinaryPolynomial_1 :=
  ((Polynomial.aeval (X 1 : BinaryPolynomial_1)).restrictScalars ℚ).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (X 0 : BinaryPolynomial_1)))

theorem to_binary_constant (d : ℚ[X]) : iterated_to_binary_polynomial (Polynomial.C d) = Polynomial.aeval (X 0 : BinaryPolynomial_1) d := by
  simp [iterated_to_binary_polynomial]

theorem to_binary_of_binary (f : BinaryPolynomial_1) : iterated_to_binary_polynomial (binary_to_iterated_polynomial f) = f := by
  have h : iterated_to_binary_polynomial.comp binary_to_iterated_polynomial = AlgHom.id ℚ BinaryPolynomial_1 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [binary_to_iterated_polynomial, iterated_to_binary_polynomial]
  exact DFunLike.congr_fun h f

theorem of_binary_to_binary (f : ℚ[X][X]) : binary_to_iterated_polynomial (iterated_to_binary_polynomial f) = f := by
  have h : binary_to_iterated_polynomial.comp iterated_to_binary_polynomial = AlgHom.id ℚ ℚ[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [binary_to_iterated_polynomial, iterated_to_binary_polynomial]
    · simp [binary_to_iterated_polynomial, iterated_to_binary_polynomial]
  exact DFunLike.congr_fun h f

def binary_iterated_polynomial_equiv : BinaryPolynomial_1 ≃ₐ[ℚ] ℚ[X][X] :=
  AlgEquiv.ofAlgHom binary_to_iterated_polynomial iterated_to_binary_polynomial (AlgHom.ext of_binary_to_binary)
    (AlgHom.ext to_binary_of_binary)

theorem exists_bezout_nonzero_constant {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : ℚ[X][X]) (d : ℚ[X]), d ≠ 0 ∧ a * G + b * H = Polynomial.C d := by
  by_cases h0 : G.natDegree = 0
  · refine ⟨1, 0, G.coeff 0, ?_, ?_⟩
    · intro h
      apply hG.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
  · have hprim := hG.isPrimitive h0
    have hirr : Irreducible (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.1 hG
    have hnd : ¬ G.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣
        H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) := fun h =>
      hGH ((hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℚ[X])).2 h)
    obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.2 hnd
    obtain ⟨b₁, hb₁, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
    obtain ⟨b₂, hb₂, wed_100⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
    refine ⟨Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u,
      Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v, b₁ * b₂,
      mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
    apply Polynomial.map_injective (algebraMap ℚ[X] (FractionRing ℚ[X]))
      (IsFractionRing.injective _ _)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu wed_100
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, wed_100, map_mul]
    linear_combination (Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv

theorem exists_binary_bezout_relation {G H : BinaryPolynomial_1} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : BinaryPolynomial_1) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 0 : BinaryPolynomial_1) r := by
  have hG' : Irreducible (binary_iterated_polynomial_equiv G) := hG.map binary_iterated_polynomial_equiv
  have h_le_1592 : ¬ binary_iterated_polynomial_equiv G ∣ binary_iterated_polynomial_equiv H := fun h => hGH (by
    simpa using map_dvd binary_iterated_polynomial_equiv.symm h)
  obtain ⟨a, b, d, hd, h⟩ := exists_bezout_nonzero_constant hG' h_le_1592
  refine ⟨binary_iterated_polynomial_equiv.symm a, binary_iterated_polynomial_equiv.symm b, d, hd, ?_⟩
  have h2 := congrArg binary_iterated_polynomial_equiv.symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h2
  rw [h2]
  exact to_binary_constant d

theorem exists_univariate_bezout_combination {G H : BinaryPolynomial_1} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : BinaryPolynomial_1) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 1 : BinaryPolynomial_1) r := by
  obtain ⟨a, b, r, hr, h⟩ := exists_binary_bezout_relation (G := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) G)
    (H := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) H)
    (hG.map (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)))
    (fun hd => hGH (by
      have hd' := map_dvd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm hd
      rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd'))
  refine ⟨(renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm a,
    (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm b, r, hr, ?_⟩
  have h2 := congrArg (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    ← Polynomial.aeval_algHom_apply] at h2
  rw [h2]
  simp [renameEquiv_symm]

theorem dvd_of_common_generic_zero {G U : BinaryPolynomial_1} {p q : ℚ[X]} (hG : Irreducible G)
    (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) (h_cont_23 : aeval ![p, q] G = 0)
    (hU : aeval ![p, q] U = 0) : G ∣ U := by
  by_contra hGU
  have key : ∀ {r : ℚ[X]} {i : Fin 2}, r ≠ 0 →
      (∃ a b : BinaryPolynomial_1, a * G + b * U = Polynomial.aeval (X i) r) → (![p, q] i).natDegree = 0 := by
    rintro r i hr ⟨a, b, h⟩
    have h2 := congrArg (aeval ![p, q]) h
    rw [map_add, map_mul, map_mul, h_cont_23, hU, mul_zero, mul_zero, add_zero,
      ← Polynomial.aeval_algHom_apply, aeval_X, ← Polynomial.comp_eq_aeval] at h2
    rcases Polynomial.comp_eq_zero_iff.1 h2.symm with h3 | ⟨-, h3⟩
    · exact absurd h3 hr
    · rw [h3, Polynomial.natDegree_C]
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := exists_binary_bezout_relation hG hGU
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := exists_univariate_bezout_combination hG hGU
  have hp : p.natDegree = 0 := by simpa using key hr₀ ⟨a₀, b₀, h₀⟩
  have hq : q.natDegree = 0 := by simpa using key hr₁ ⟨a₁, b₁, h₁⟩
  omega

theorem coprime_quadrics_chart_intersection {G B : BinaryPolynomial_1} (hG : Irreducible G) (h_le_2615 : ¬ G ∣ B) :
    {z : ℤ × ℤ | val G z = 0 ∧ val B z = 0}.Finite := by
  have scaled_root_bound : ∀ {a b : BinaryPolynomial_1} {r : ℚ[X]} {i : Fin 2}, a * G + b * B = Polynomial.aeval (X i) r →
      ∀ z : ℤ × ℤ, val G z = 0 → val B z = 0 → r.eval (![(z.1 : ℚ), (z.2 : ℚ)] i) = 0 := by
    intro a b r i h z h_loc_3456 h_mem_1702
    have h2 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) h
    have differential_eq : aeval ![(z.1 : ℚ), (z.2 : ℚ)] G = 0 := h_loc_3456
    have submodule_independence : aeval ![(z.1 : ℚ), (z.2 : ℚ)] B = 0 := h_mem_1702
    rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, aeval_X,
      differential_eq, submodule_independence, mul_zero, mul_zero, add_zero] at h2
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h2.symm
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := exists_binary_bezout_relation hG h_le_2615
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := exists_univariate_bezout_combination hG h_le_2615
  refine (((Polynomial.finite_setOfPred_isRoot hr₀).preimage
    (Int.cast_injective (α := ℚ)).injOn).prod
    ((Polynomial.finite_setOfPred_isRoot hr₁).preimage
      (Int.cast_injective (α := ℚ)).injOn)).subset ?_
  rintro z ⟨h_loc_3456, h_mem_1702⟩
  exact ⟨by simpa using scaled_root_bound h₀ z h_loc_3456 h_mem_1702, by simpa using scaled_root_bound h₁ z h_loc_3456 h_mem_1702⟩

end has_bounded_algebraic_relation.IntegralPolynomialRelations

end w_arith.Deduction_1.BinaryValues_1
