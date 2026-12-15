import P.ExistsAnalyticInverseAdd_M59825

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field

theorem ideal_factorization_condition_8 : matrix_row_condition_of_dedekind := by
  intro hC hR hD F K _ _ _ _ g D y
  refine ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => e ▸ D.residue_is_integral f hf⟩
  obtain ⟨_, -, -, hI⟩ := hR F K g D
  obtain ⟨t, n⟩ := D.transcendental_and_finite_dimensional_1
  obtain ⟨t', n'⟩ := D.transcendental_and_finite_dimensional
  obtain ⟨-, -, -, hP, -⟩ := hC F K _ t n
  obtain ⟨-, -, -, hP', hE⟩ := hC D.κ D.L _ t' n'
  obtain ⟨m, ⟨⟨hm, e'⟩, e⟩, hg⟩ := ((((hE y hy).and (D.prime_matrix_condition_of_siegel_geometry.2.2 _ D.regular.1).2.2).and
    (D.prime_matrix_condition_of_siegel_geometry.1.2 _ fun h => D.regular.1 (D.residue_mem_range_of_mem_range _ h)).2.2).and (eventually_gt_atTop g)).exists
  have hpos : 0 < finrank F (bounded_degree_values F D.φ.1 m) := by
    have := finrank_pos (R := F⟮D.φ.1⟯) (M := K)
    nlinarith
  obtain ⟨W, hW, hd⟩ := hD F K g D _ (Module.finite_of_finrank_pos hpos)
  rw [D.regular.2] at e'
  have := Module.finite_of_finrank_pos (R := D.κ) (M := bounded_degree_values D.κ (D.ρ D.φ) m) (by omega)
  have key : W = bounded_degree_values D.κ (D.ρ D.φ) m := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h1, h2⟩ := (hP m f).1 hf
    refine (hP' m _).2 ⟨D.residue_is_integral f (((hI _ (.inl rfl)).2 _).2 ⟨f.2, h1⟩), ?_⟩
    have h : IsIntegral (Algebra.adjoin D.κ {D.ρ D.exi_104}) (D.ρ (f * D.exi_104 ^ m)) :=
      D.swap.residue_is_integral (f * D.exi_104 ^ m) (((hI _ (.inr rfl)).2 _).2
        ⟨(f * D.exi_104 ^ m).2, by simpa [ResidueFieldSpecialization.exi_104, div_eq_mul_inv] using h2⟩)
    rwa [map_mul, map_pow, D.matrix_reduction_mul_inv, inv_pow, ← div_eq_mul_inv] at h
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hm)
  exact ⟨f, ((hI _ (.inl rfl)).2 _).2 ⟨f.2, ((hP m f).1 hf).1⟩, rfl⟩

end w_arith.PolynomialLinearAlgebra_1.Field
