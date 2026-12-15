import P.ExistsBoundedRadicalCertificate_M02337
import P.AevalPderivPolynomialAeval_M61267
set_option autoImplicit false

namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem norm_bound_of_differential_estimates : SearchEncodingBounds → analytic_measure_condition_1 → radical_certificate_analytic_extension := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, exists_congruent_lift_of_small_coordinates⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : GeneratedDegreeBound n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨local_analytic_sublevel_bound_1.ana_103 hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, local_analytic_sublevel_bound_1.uniform_bound_of_projective_generators hs' hg h⟩,
    fun g Y Φ η t₀ h v => local_analytic_sublevel_bound_1.aev_100 hs' g Y h v ((exists_congruent_lift_of_small_coordinates Φ t₀ h).2.2 η v).1⟩

end SmoothHypersurfaces_1.centralizes_rational_vector
