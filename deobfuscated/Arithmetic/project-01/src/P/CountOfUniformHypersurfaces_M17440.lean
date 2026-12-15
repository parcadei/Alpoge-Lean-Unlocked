import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsExponentialCountingParameters_M35240

noncomputable section

open Submodule Set

namespace ProjectiveVarieties_1.K

theorem count_of_uniform_hypersurfaces : UniformHypersurfaceHypotheses → finrank_span_pow_bound_by_trdeg → Count_1 := by
  intro o hH k E _ _ _ _ n r z D η hF _ nonvanishing_on_closed_ball_of_frequently blo_104 f
  obtain ⟨C, hC⟩ := blo_104
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.der_100 k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := PolynomialDegree_9.exists_normal_closure_valuations z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, h_le_7456⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x)) := subset_span ⟨0, rfl⟩
  refine PolynomialDegree_9.exists_quartic_duplication_matrix z hF.tb.1 η nonvanishing_on_closed_ball_of_frequently (span k (range (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer z))) (span k (range (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 h_le_7456 hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact PolynomialDegree_9.transform_le_transform_iff hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end ProjectiveVarieties_1.K
