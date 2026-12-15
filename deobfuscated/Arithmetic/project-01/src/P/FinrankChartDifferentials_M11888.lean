import P.DifferentialBasisOfUnitDet_M27724

namespace w_arith.Hyperbolic_1.PrimeFieldPolynomial

open TensorProduct w_arith.V.SchemeSetting_1

theorem finrank_base_change_eq_generic_rank {S M F : Type} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Flat S M] [Module.Finite S M] [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] M) = Module.rankAtStalk M (⊥ : PrimeSpectrum S) := by
  calc Module.finrank F (F ⊗[S] M) = Module.rankAtStalk (F ⊗[S] M) (⊥ : PrimeSpectrum F) :=
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := F) (M := F ⊗[S] M)) ⊥).symm
    _ = Module.rankAtStalk M ((⊥ : PrimeSpectrum F).comap (algebraMap S F)) :=
        Module.rankAtStalk_baseChange _
    _ = Module.rankAtStalk M (⊥ : PrimeSpectrum S) :=
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat M bot_le).symm

theorem differential_rank_bound {k S L F : Type} [Field k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.Smooth k S] [Field L] [Algebra S L] [Field F] [Algebra S F] {d : ℕ}
    (hd : Module.finrank L (L ⊗[S] Ω[S⁄k]) = d) : Module.finrank F (F ⊗[S] Ω[S⁄k]) = d := by
  rw [finrank_base_change_eq_generic_rank, ← hd, finrank_base_change_eq_generic_rank]

theorem fraction_ring_of_chart {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
    (b : Fin (Y.M + 1)) : IsFractionRing (Y.exists_chart_for_parameter_fiber b) K := by
  set T : Set K := Set.range fun i => Y.x i / Y.x b
  have htop : IntermediateField.adjoin k T = ⊤ := by
    rw [eq_top_iff, ← Y.integral_comparison_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hx : Y.x i = (Y.x i / Y.x b) / (Y.x 0 / Y.x b) := by
      rw [Y.x_zero, div_div_div_cancel_right₀ (Y.x_ne b), div_one]
    rw [hx]
    exact div_mem (IntermediateField.subset_adjoin k T ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin k T ⟨0, rfl⟩)
  refine .of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k T := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨a, ha⟩, ⟨c, hc⟩, rfl⟩

theorem finrank_chart_differentials {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    (Y : ProjectiveImageCriterion k K) (hK : HasTrdeg_1 k K n) (b : Fin (Y.M + 1)) :
    Module.finrank K (K ⊗[Y.exists_chart_for_parameter_fiber b] Ω[Y.exists_chart_for_parameter_fiber b⁄k]) = n := by
  have := fraction_ring_of_chart Y b
  have : Algebra.FormallyEtale (Y.exists_chart_for_parameter_fiber b) K :=
    .of_isLocalization (nonZeroDivisors (Y.exists_chart_for_parameter_fiber b))
  obtain ⟨ξ, hξ⟩ := hK
  obtain ⟨B, -⟩ := exists_basis_of_algebraic_adjoin hξ
  rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k (Y.exists_chart_for_parameter_fiber b) K).equiv.finrank_eq,
    Module.finrank_eq_card_basis B, Fintype.card_fin]

end w_arith.Hyperbolic_1.PrimeFieldPolynomial
