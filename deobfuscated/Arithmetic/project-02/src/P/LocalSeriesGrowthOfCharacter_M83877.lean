import P.ModelLiftingPrinciples_M30599

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance

open scoped LaurentSeries

private theorem local_series_growth_of_character {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : laurent_embedding_bound_1 g χ v ι μ) : local_series_growth g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, wed_100, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, wed_100⟩

theorem differential_valuation_criterion_1 : differential_valuation_bound_2 := by
  intro g r ε B h F _ _ hr A S hA h_loc_10644
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, eval2_smul_of_is_homogeneous⟩ := h_loc_10644 w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, eval2_smul_of_is_homogeneous, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => local_series_growth_of_character,
    fun v => (hν v).imp fun _ => local_series_growth_of_character, hfin, hsum⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
