import P.RadicalModuleHypotheses_M20782
import P.ExistsSpanningFieldGenerators_M10104

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties_1

theorem shafarevich_of_geometric_reduction : ∀ a b, Szpiro_1 a b → shafarevich_finiteness_3 a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    SmoothHypersurfaces_1.PolynomialSpan_4.fin (SmoothHypersurfaces_1.PolynomialSpan_4.exists_spanning_field_generators _)
  refine ⟨(hf.finite_subsets.image fun G => exists_nsmul_mem_lattice_span (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end ProjectiveVarieties_1
