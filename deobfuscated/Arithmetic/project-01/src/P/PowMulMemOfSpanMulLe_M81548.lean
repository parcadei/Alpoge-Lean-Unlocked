import P.MeasureEstimateOfContinuousGraph_M74162
import P.SqLeSumNormPowSq_M74014
import P.ArithmeticSchemeConditionHolds_M46280
import P.ResidueMatrixBound_M69575

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.GeneratedDegreeBound
open Matrix NumberFieldEmbeddings_1

theorem riemann_theta_addition {K : Eff_100.Equ_100} {A : Eff_100.Abe_100 K} {e : Eff_100.Alg_100 →+* ℂ} {g : ℕ} (F : Com_100 A e g) :
    ∃ E, IsPolarizationOfExponent F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : PairedCoreHypotheses.AbelianUniformizationCondition (X := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) F.parameter F.exp := ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  obtain ⟨H, h1, h2⟩ := DualLieFrames.T.local_section_differential (B := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) x (PairedCoreHypotheses.submodule_topology_property K (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := gram_form_eq_quadratic_of_sum h1 F.flat_graded_frame.1 F.flat_graded_frame.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem pow_mul_mem_of_span_mul_le {K : Eff_100.Equ_100} {χ : Eff_100.compatible_group_actions K →* arithmetic_scheme_data} (h : equivariant_character_condition χ) (s : Eff_100.compatible_group_actions K) : χ s ∈ compatible_residues := by
  simp only [compatible_residues, Subring.mem_iInf]
  exact fun N N' d => cyclotomic_exponents_compatible s.1 (χ s) (h s) N N' d

theorem exi_104 {K : Eff_100.Equ_100} [NumberField K] {A : Eff_100.Abe_100 K} {e : Eff_100.Alg_100 →+* ℂ} {g : ℕ}
    (F : Com_100 A e g) {χ : Eff_100.compatible_group_actions K →* arithmetic_scheme_data} (h : equivariant_character_condition χ) :
    ∃ E, is_compatible_complex_structure F.complex E ∧ ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := riemann_theta_addition F
  obtain ⟨c1, c2⟩ := arithmetic_scheme_condition_holds_3 K A e g F χ h E 0 hE
  let v : arithmetic_scheme_data →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine paired_frame_bound_of_det F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (is_compatible_complex_structure F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (local_parameter_add (R := ℝ) a b)).mpr this

end TorsionPoints_1.P.GeneratedDegreeBound

open TorsionPoints_1.P.GeneratedDegreeBound Matrix in
theorem TorsionPoints_1.P.cont_diff_and_polynomial_of_linear_generators (_ : TorsionPoints_1.multivariate_polynomial_condition_3) : TorsionPoints_1.field_valuation_hypothesis := by
  intro K _
  obtain ⟨χ, h⟩ := NumberFieldEmbeddings_1.exists_equivariant_character K
  refine ⟨fun s => ⟨χ (TorsionPoints_1.exists_independent_descent s), pow_mul_mem_of_span_mul_le h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := exi_104 F h
  refine ⟨E, by rw [hj]; exact sq_le_sum_norm_pow_sq F.flat_graded_frame.1 F.flat_graded_frame.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (TorsionPoints_1.exists_independent_descent s))ᵀ * E.map (↑) * F.law (TorsionPoints_1.exists_independent_descent s) = χ (TorsionPoints_1.exists_independent_descent s) • E.map (↑) := c (TorsionPoints_1.exists_independent_descent s)
  rw [← hl] at k
  have z : (TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues E).map TorsionPoints_1.compatible_residues.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast TorsionPoints_1.compatible_residues.subtype (E i l)
  apply Matrix.map_injective (f := TorsionPoints_1.compatible_residues.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
