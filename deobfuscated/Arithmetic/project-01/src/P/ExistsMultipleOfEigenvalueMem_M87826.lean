import P.WedgeDerivativePullbackSmul_M39739
import P.SymplecticSimilitudeProductTransport_M86240
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem special_linear_polynomial_differential_condition.scaled_det_eq_of_mem_span {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] analytic_parameter_space_3) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) analytic_parameter_space_3,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem special_linear_polynomial_differential_condition.exists_multiple_of_eigenvalue_mem {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = completion_tuple b (K.translated_coordinate_estimate (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.exists_multiple_of_eigenvalue_mem b (List.ofFn μ) Ω := by
  rw [ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem, List.map_ofFn, funext h]
  rfl

theorem analytic_diff_of_matrix_and_ring : AnalyticContinuityHypotheses → analytic_differential_condition_38 → transformed_local_section_compatibility → log_deriv_analytic_chart_condition := by
  intro o t1 dot_product_singleton_words σ J J'
  have om := o.finite_witnesses_for_derivation_defect_drop
  have definable_of_prime_presentations := o.analytic_subfield_condition
  have eigenvalue_valuation_eq_of_integral_left_mul := o.box_residue
  obtain ⟨m, ⟨Γ⟩⟩ := o.extend_with_witnesses (σ.r * σ.n)
  have h1 : ∀ G : J' → GeneratedDegreeBound σ.N', ∃ (Z : CompactChartedSpace (σ.r * σ.n)) (ε : Z.M → transform_compatible σ.N'),
      (∃ (Z' : CompactChartedSpace (σ.r * σ.n)) (ε' : Z'.M → transform_compatible σ.N'), HomogeneousMetricData σ.d' G Z' ε') → HomogeneousMetricData σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : CompactChartedSpace (σ.r * σ.n)) (ε' : Z'.M → transform_compatible σ.N'), HomogeneousMetricData σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@CompactChartedSpace.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε int_109 using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (PolynomialSpan_3.symplectic_similitude_product_transport (Fin r × Fin r)).some
  have ι' := fun r => (PolynomialSpan_3.symplectic_similitude_product_transport (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → GeneratedDegreeBound σ.N') →ₗ[ℂ] Matrix (Fin (K G).exi_111) (Fin (K G).exi_111) ℂ, HomogeneousMetricData σ.d' G (Z G) (ε G) →
      ∀ ξ μ, bounded_algebraic_relation σ.d' G ξ (ε G) μ → θ ξ = completion_tuple (b G) ((K G).translated_coordinate_estimate μ) := fun G => by
    by_cases h : HomogeneousMetricData σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (eigenvalue_valuation_eq_of_integral_left_mul.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ coordinate_values μ' p q => definable_of_prime_presentations _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v coordinate_values).2 μ' q).1
    refine (PolynomialSpan_3.exists_linear_combination_witness (fun ξ μ => bounded_algebraic_relation σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ coordinate_values μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a coordinate_values μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : CompatibleCoordinateModel σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → transform_compatible σ.N)
      (γ : Fin σ.r → (Z G').M → transform_compatible (σ.r * σ.n)), HomogeneousMetricData σ.d' G' (Z G') (ε G') → ∀ G : J → GeneratedDegreeBound σ.N, HomogeneousCoordinateCompatibility G G' P →
        transformed_chart_condition G' P (ε G') Ω ∧ transform_family_condition G' P (ε G') 1 e ∧ ∀ i, chart_coordinate_compatibility (e i) (γ i) := fun G' P => by
    by_cases h : HomogeneousMetricData σ.d' G' (Z G') (ε G') ∧ ∃ G : J → GeneratedDegreeBound σ.N, HomogeneousCoordinateCompatibility G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, h_mem_2487⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := dot_product_singleton_words σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.AnalyticMatrices _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨h_mem_2487, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ theta_pos_1 using fun G' => special_linear_polynomial_differential_condition.scaled_det_eq_of_mem_span (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').exi_111 : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ exi_110 ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨int_109 G' h, ?_, fun G P => h3 G' P (int_109 G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (theta_pos_1 G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').exi_111 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (exi_110 M)) (hθ G' (int_109 G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').exi_111 (ev u)) (special_linear_polynomial_differential_condition.exists_multiple_of_eigenvalue_mem (K G') (b G') μ (Ω G' P) fun i => hθ G' (int_109 G' h) _ _ (v i))

end ProjectiveVarieties_1.centralizes_rational_vector
