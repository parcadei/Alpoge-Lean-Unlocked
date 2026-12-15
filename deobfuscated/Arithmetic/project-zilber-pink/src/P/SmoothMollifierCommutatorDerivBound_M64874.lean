import P.EquivariantDomainMap_M94474
import P.ArithmeticAction_M89826
import P.ConjugateProjectorIntertwining_M42012

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.FiniteIntegralSums_1
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation}

theorem is_algebraic_of_mul_le_span_pow (m : T.PadicComplexRealization) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ Alg_100) (f : T.R) : T.ev x f ∈ Alg_100 := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ Alg_100 := fun a ha =>
    m.generated_subring_le (S := Alg_100.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap Alg_100 T.R c) ∈ Alg_100 from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* Alg_100 := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun a => hA a a.2
  have i : IsIntegral Alg_100 (T.ev x f) := (m.is_integral_over_top f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ Alg_100 := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem smooth_mollifier_commutator_deriv_bound (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) {o : ProjectiveRealization T D} {C : D.LevelIndexedCoordinateFamily} {M : ℕ} {m : T.PadicComplexRealization} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.complex_matrix_function_condition (o.pr x)) : NaturalScalarFamilyCondition x := by
  obtain ⟨a, e, hz, -⟩ := hm.exists_veronese_factorization
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ Alg_100 := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.map_zeta_ratio_inv_action i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (is_algebraic_of_mul_le_span_pow m hq f) (is_algebraic_of_mul_le_span_pow m hq g))

end finite_scale_index.valuation_matrix_subring.FiniteIntegralSums_1
