import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem analytic_polynomial_condition_of_local_tests : analytic_polynomial_condition := by
  intro Λ _ G N hsep
  classical
  set I : Ideal Λ[X] := Ideal.span {G, derivative G} with hI
  suffices h : C N ∈ I.radical by
    obtain ⟨e, he⟩ := h
    exact ⟨e, by simpa [indexed_coordinate_family_condition, map_pow] using he⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro Q ⟨hIQ, hQ⟩
  by_contra hN
  let K := FractionRing (Λ[X] ⧸ Q)
  let ψ : Λ[X] →+* K := (algebraMap (Λ[X] ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  let ρ : Λ →+* K := ψ.comp C
  have hψ : ∀ p : Λ[X], (p.map ρ).eval (ψ X) = ψ p := by
    intro p
    rw [eval_map]
    have : eval₂RingHom ρ (ψ X) = ψ := by
      ext a <;> simp [ρ]
    exact congrArg (fun f : Λ[X] →+* K => f p) this
  have house_zero_2 : ∀ p ∈ I, ψ p = 0 := by
    intro p hp
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hIQ hp)]
  have h_le_7320 : ρ N ≠ 0 := by
    intro h0
    apply hN
    have h1 : algebraMap (Λ[X] ⧸ Q) K (Ideal.Quotient.mk Q (C N)) = 0 := h0
    rw [← map_zero (algebraMap (Λ[X] ⧸ Q) K)] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ K h1)
  obtain ⟨a, b, hab⟩ := hsep K ρ h_le_7320
  have h := congrArg (eval (ψ X)) hab
  rw [derivative_map] at h
  simp only [eval_add, eval_mul, eval_one, hψ] at h
  rw [house_zero_2 G (Ideal.subset_span (by simp)),
    house_zero_2 (derivative G) (Ideal.subset_span (by simp))] at h
  simp at h

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
