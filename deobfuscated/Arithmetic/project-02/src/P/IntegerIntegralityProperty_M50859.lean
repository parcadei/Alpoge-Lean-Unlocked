import P.GermEmbedding_M47192

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor

private lemma finite_quotient_of_aeval_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] (y : R)
    (hy : Algebra.adjoin K {y} = ⊤) (J : Ideal R) (p : Polynomial K) (hp : p ≠ 0)
    (h_le_8376 : Polynomial.aeval y p ∈ J) : Module.Finite K (R ⧸ J) := by
  set z := Ideal.Quotient.mkₐ K J y
  have hz : IsIntegral K z := by
    refine (IsAlgebraic.isIntegral ⟨p, hp, ?_⟩)
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h_le_8376
  have htop : Algebra.adjoin K {z} = ⊤ := by
    rw [show ({z} : Set (R ⧸ J)) = Ideal.Quotient.mkₐ K J '' {y} by simp [z], Algebra.adjoin_image, hy,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K J
  have : Module.Finite K (Algebra.adjoin K {z}) := hz.fg_adjoin_singleton |> Module.Finite.iff_fg.mpr
  rw [htop] at this
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := K) (A := R ⧸ J)).toLinearEquiv

private lemma finite_quotient_of_finite_over_adjoin {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (y : A) [Module.Finite (Algebra.adjoin K {y}) A] (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite K (A ⧸ I) := by
  set S := Algebra.adjoin K {y}
  set J : Ideal S := I.comap (algebraMap S A)
  have blo_104 : J ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxI (Algebra.IsIntegral.isIntegral x)
  obtain ⟨c, h_loc_7048, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot blo_104
  have h_mem_2362 : (c : A) ∈ Set.range (Polynomial.aeval (R := K) y) := by
    rw [← AlgHom.coe_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.2
  obtain ⟨p, hp⟩ := h_mem_2362
  set y' : S := ⟨y, Algebra.self_mem_adjoin_singleton K y⟩
  have hpc : Polynomial.aeval y' p = c := by
    apply Subtype.val_injective
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply S.val y' p).symm
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hpc, map_zero])
  have hy' : Algebra.adjoin K {y'} = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Module.Finite K (S ⧸ J) := finite_quotient_of_aeval_mem y' hy' J p hp0 (hpc ▸ h_loc_7048)
  have : I.LiesOver J := ⟨rfl⟩
  exact Module.Finite.trans (S ⧸ J) (A ⧸ I)

theorem integer_integrality_property : absolute_value_bound_condition_28 := by
  intro cells F _ g A I hA hI
  obtain ⟨-, h_loc_11950, weight_difference_bound⟩ := hA
  have h_loc_22401 := cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence F g A
  obtain ⟨C, hC, -, h_loc_16034⟩ := h_loc_22401.1 h_loc_11950 weight_difference_bound
  have h_monic_17 : Genus_1.laurent_series_condition (2 * g + 1) (C.f (2 * g + 1)) :=
    (cells.specializes_to_endomorphism_polynomial.core_identity_2 F g C hC).2.1 _ (by omega)
  have hmem : C.f (2 * g + 1) ∈ A := h_loc_16034 ▸ Algebra.subset_adjoin ⟨_, rfl⟩
  obtain ⟨hfin, -⟩ := (h_loc_22401.2 C hC h_loc_16034).2.2 (2 * g + 1) ⟨_, hmem⟩ h_monic_17 (by omega)
  exact finite_quotient_of_finite_over_adjoin (⟨_, hmem⟩ : A) I hI

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
