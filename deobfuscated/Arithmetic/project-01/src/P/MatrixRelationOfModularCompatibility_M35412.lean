import P.WedgeDerivativePullbackSmul_M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem matrix_relation_of_modular_compatibility_1 : ScaledAnalyticConditions → ∀ N n d : ℕ, ∃ u u' : ℕ,
    presentation_stability_condition fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → SubspaceDivisorData.matrix_relation_of_modular_compatibility J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, constantZero_1, hB⟩ := o.AbsoluteValueDifferentiation n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.ComplexMatrix_1 σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ integral_projection_criterion hg y hy j v R ρ maximal_valuation_difference family_projection_1 hR hρ => ?_⟩
  have local_pair_relation : 0 ≤ R := zero_le_one.trans maximal_valuation_difference
  rcases family_projection_1.eq_or_lt with rfl | family_projection_1
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, HomogeneousMetricData σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : CompactChartedSpace σ.n) (ε : X.M → transform_compatible σ.N), t ∈ U → HomogeneousMetricData σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ h_arg_7986 using ex
  choose μ hμ using fun i => (o.box_residue.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.box_residue.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ h_arg_7986 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, theta_pos_1⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, exists_invariant_of_bounded_degree⟩ := o.elliptic_derivative_bound σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (h_arg_7986 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, self_adjoint_lie_projection_option, -, Φ, μ', mt, triangle_defect, -⟩ := o.matrix_index_family_2 σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) exists_invariant_of_bounded_degree fr fun i => ⟨o.AnalyticLinearMaps σ J J' p U G G' P hc G₁ g f₁ integral_projection_criterion hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (h_arg_7986 y hy) mp exists_invariant_of_bounded_degree.1 (hμ i) (hν i), by
      rw [← (o.analytic_subfield_condition _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.half_support_integral _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, self_adjoint_lie_projection_option⟩).2.1 (v i))
        ((o.box_residue.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (triangle_defect y self_adjoint_lie_projection_option (v i) _ (hμ i))]
      exact o.matrix_continuity_1 _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y self_adjoint_lie_projection_option _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (h_arg_7986 y hy) (hν i) maximal_valuation_difference family_projection_1 (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have quadratic_forms_eq_sum_embeddings : ∀ β : Fin (D.K (G' y)).exi_111 → ℂ, exists_bounded_radical_certificate β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : valuation_le_aeval_pow D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).exists_multiple_of_eigenvalue_mem b [] (D.Ω (G' y) (P y)))) :=
    (theta_pos_1 (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : valuation_le_aeval_pow D.ϑ G' P y v = _ := theta_pos_1 (P y) j _ μ hμ
  rw [quadratic_forms_eq_sum_embeddings, quadratic_forms_eq_sum_embeddings, ← e0, ← e1, ← mul_pow] at key
  have mul_106 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine mul_106.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end ProjectiveVarieties_1.centralizes_rational_vector
