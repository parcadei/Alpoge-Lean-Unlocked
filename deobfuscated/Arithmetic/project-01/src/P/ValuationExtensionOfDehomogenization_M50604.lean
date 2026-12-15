import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M52595

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties_1

theorem valuation_extension_of_dehomogenization : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → geometric_reduction_of_integral_family := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, h_mem_2304, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := o.field N E (AlgebraicClosure E) (exists_nsmul_mem_lattice_span (gen G))
  have hP' : P = (exists_nsmul_mem_lattice_span (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext h_mem_2304
  refine PolynomialNormalization.exists_quartic_duplication_matrix x l hp.one hp.top (exists_nsmul_mem_lattice_span (gen G)) hp.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := PolynomialNormalization.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := map_ring_bifiltration_exp_mul_exp (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, PolynomialNormalization.const π 1 (g 0) (h1 0), PolynomialNormalization.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end ProjectiveVarieties_1
