import P.RationalBoxApproximation_M48317
import P.ExistsExponentialCountingParameters_M22059
set_option autoImplicit false

namespace CanonicalHeights_1.P.MatrixReindexing_1
open CanonicalHeights_1.P.Gal_100

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : ProjectiveThetaUniformization e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, HomogeneousEliminationData (y P) (x (θ P) ∘ σ)) :
    ∃ u', ProjectiveThetaUniformization e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.exists_kernel_vector_or_bounded_multiplier, f.base.proj_comp_smul_add, fun a => (f.base.exists_theta_mem_mul_with_smul_identity _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal, differentiable_pi.2 fun j => differentiable_pi.1 f.aeval_mem_span_of_quotient_span.diff (σ.symm j),
      fun l hl => (f.aeval_mem_span_of_quotient_span.eve_101 l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (adjoin_generator_comparison σ h), fun z a h => ?_, fun z w c h => f.inj z w c (adjoin_generator_comparison σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem exists_complex_lattice_realization (mod : uniform_valuative_condition) (exists_independent_descent : number_field_prime_condition_16) (vr : arithmetic_chart_condition) (ideal_condition_of_matrix_condition : dedekind_arithmetic_condition_23) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : LevelFieldConditions} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : LevelEliminationConditions k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : w_arith.AbelianHeights_1.AbelianVariety_1 k) (_ : ProjectiveCoordinateCover A (Fintype.card ι)) (θ : TranslatedThresholdFamily A ≃+ T), (∀ a, LocalAutomorphismCompatibility k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), ProjectiveThetaUniformization e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.mem_of_coordinate_extension q.generated_algebra_1 M.inj (fun y frame_residual h => M.cut y frame_residual fun p hp => by
    obtain ⟨P, hP⟩ := gram_form_eq_quadratic_of_sum p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.cont_diff_and_polynomial_of_linear_generators.minimal_relation_of_independent_eval fun γ a =>
      (exists_independent_descent ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := ideal_condition_of_matrix_condition k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := E.exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ θ σ x (h1 y E.scalar_tower_polynomial_comparison)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end CanonicalHeights_1.P.MatrixReindexing_1

theorem CanonicalHeights_1.P.affine_relation_arithmetic_action (mod : CanonicalHeights_1.uniform_valuative_condition) (exists_independent_descent : CanonicalHeights_1.number_field_prime_condition_16) (vr : CanonicalHeights_1.arithmetic_chart_condition) (ideal_condition_of_matrix_condition : CanonicalHeights_1.dedekind_arithmetic_condition_23) : CanonicalHeights_1.polynomial_arithmetic_valuation_condition := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := CanonicalHeights_1.P.MatrixReindexing_1.exists_complex_lattice_realization mod exists_independent_descent vr ideal_condition_of_matrix_condition M e
  exact ⟨_, h⟩
