import P.BoundedProjectionData_M33457
import P.ValuationExtensionOfSpecialHeight_M23307

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z
open MvPolynomial Filter Topology
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma mem_algebraic_locus_iff_1 : y ∈ upper_half_plane_quadruple η ↔ ∀ Q : MvPolynomial κ Alg_100, aeval η Q = 0 → aeval y Q = 0 := by
  rw [upper_half_plane_quadruple, polynomial_relation_ideal, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨is_admissible_matrix.scalar_extension_property.spec_stalk_over_iff.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := is_admissible_matrix.scalar_extension_property.spec_stalk_over_iff.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma constraint_entry_diag : η ∈ upper_half_plane_quadruple η := mem_algebraic_locus_iff_1.2 fun _ => id
lemma upper_half_plane_comp (π : κ' → κ) (h : y ∈ upper_half_plane_quadruple η) : y ∘ π ∈ upper_half_plane_quadruple (η ∘ π) := mem_algebraic_locus_iff_1.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact mem_algebraic_locus_iff_1.1 h _ e
lemma aeval_eq_zero_of_specialization_2 (h : y ∈ upper_half_plane_quadruple η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap Alg_100] at e ⊢
  exact mem_algebraic_locus_iff_1.1 h _ e
lemma not_mem_relation_ideal_of_eval_ne_zero {P : MvPolynomial κ ℂ} (h : y ∈ upper_half_plane_quadruple η) (e : eval y P ≠ 0) : P ∉ polynomial_relation_ideal Alg_100 η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : BoundedProjectionData s → κ → ℂ} {w : BoundedProjectionData s}
lemma FilteredRationalSection.ev (h : FilteredRationalSection η I β w) : ∀ᶠ w' in 𝓝 w, FilteredRationalSection η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma FilteredRationalSection.lift_unique_of_jacobian (h : FilteredRationalSection η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ upper_half_plane_quadruple η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma FilteredRationalSection.comp (π : κ' → κ) {I' : Fin s → κ'} (h : FilteredRationalSection η (π ∘ I') β w) : FilteredRationalSection (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨upper_half_plane_comp π a.1, a.2⟩⟩
lemma FilteredRationalSection.congr (h : FilteredRationalSection η I β w) (e : β =ᶠ[𝓝 w] β') : FilteredRationalSection η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : BoundedProjectionData s → Fin s → BoundedProjectionData s} {f f' : BoundedProjectionData s → ℂ}
lemma eventually_eq_apply_of_eventually_eq (e : f =ᶠ[𝓝 w] f') : ∀ l, iterated_directional_deriv A l f =ᶠ[𝓝 w] iterated_directional_deriv A l f'
  | [] => e
  | a :: l => (eventually_eq_apply_of_eventually_eq e l).fderiv.mono fun p h => congrArg (fun T : BoundedProjectionData s →L[ℂ] ℂ => T (A p a)) h
lemma projection_growth_bound.congr {i : ℕ} {x : ℝ} (h : projection_growth_bound A i f w x) (e : f =ᶠ[𝓝 w] f') : projection_growth_bound A i f' w x := fun l hl =>
  (eventually_eq_apply_of_eventually_eq e l).self_of_nhds ▸ h l hl
lemma auxiliary_degree_bound_congr {i : ℕ} {g g' : LabelledRowArray s i → BoundedProjectionData s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : exists_auxiliary_polynomial_degree_bound A g w = exists_auxiliary_polynomial_degree_bound A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (eventually_eq_apply_of_eventually_eq (e μ) _).self_of_nhds)
lemma analytic_derivative_pairing (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (iterated_directional_deriv A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (BoundedProjectionData s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (analytic_derivative_pairing a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma analytic_at_auxiliary_polynomial {i : ℕ} {g : LabelledRowArray s i → BoundedProjectionData s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (exists_auxiliary_polynomial_degree_bound A g) w := by
  unfold exists_auxiliary_polynomial_degree_bound
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => analytic_derivative_pairing a (h _) _)

end finite_scale_index.Z
