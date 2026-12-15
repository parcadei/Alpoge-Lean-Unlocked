import P.IntegralThetaFamily_M09421
import P.NonemptyComplexEmbedding_M29630
import P.ExistsChartForParameterFiber_M57298

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField MvPolynomial is_dependent_over_set TensorProduct

theorem WittLiftSubtractionCompatibility.exi_108 {K : Equ_100} {A : Abe_100 K} {ι F Ω : Type} [Field F] [Field Ω] {c : AffineRatioCover A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : WittLiftSubtractionCompatibility c O π (ψ.comp i) T) :
    WittLiftSubtractionCompatibility c O π i (T.comap ψ) := by
  let c' : SmoothCoordinateFrame A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, projective_polynomial_condition (T.comap ψ) x 1 ↔ projective_polynomial_condition T (fun k => ψ (x k)) 1 := by simp [projective_polynomial_condition]
  have co : ∀ {P : WittCoordinateLift A i} {x}, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x →
      c.represents_in_ratio_cover (WittCoordinateLift.map A ψ rfl P).derivation_compatibility_of_realizations fun k => ψ (x k) := fun h => SmoothCoordinateFrame.EtaleSolution.map c' ψ h
  refine ⟨fun P Q x y hx hy exists_uniform_factorial_threshold gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx exists_uniform_factorial_threshold => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 exists_uniform_factorial_threshold) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.exists_etale_solution (P - Q).derivation_compatibility_of_realizations
    obtain ⟨a, rfl⟩ := (SmoothCoordinateFrame.EtaleSolution.smul c' (co hz)).1 (map_sub (WittCoordinateLift.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (SmoothCoordinateFrame.EtaleSolution.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 exists_uniform_factorial_threshold)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem integral_cover_of_local_compatibility : arithmetic_geometry_bound_1 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K Alg_100)).toAlgebra
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := nonempty_complex_embedding_2 K F
  have hw : w = int_106.Int_102.pol_102 (E.e.comp (algebraMap K Alg_100)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := valuation_tensor_extension ψ ⟨e, fun _ => rfl⟩ (S := finite_place_subring E.e) hR (Subring.ext fun z =>
    (int_106.Int_102.valuation_le_one_iff_norm_le_one_1 (E.e.comp (algebraMap K Alg_100))).symm.trans (hw ▸ .rfl))
  exact .exi_108 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end NumberFieldEmbeddings_1
