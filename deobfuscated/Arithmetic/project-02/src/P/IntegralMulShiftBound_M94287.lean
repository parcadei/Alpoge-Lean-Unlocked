import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

namespace AbsoluteValueIndependence

open Matrix Module

variable {k J : Type} [Field k] {r : ℕ}

theorem exi_129 [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) :
    ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0 := by
  classical
  have hrk : A.rank = r := by
    simpa using LinearIndependent.rank_matrix (M := A) h
  have htop : Submodule.span k (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrk, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' k A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ k (Fin r → k) := Basis.mk hli (by rw [commuting_matrix_polynomial_relation, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent k (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero

theorem linear_independent_of_eval_det_ne_zero (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (h : (A.submatrix id σ).det ≠ 0) : LinearIndependent k A := by
  have hu : IsUnit (A.submatrix id σ) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
  have height_bihomogeneous_le : LinearIndependent k (A.submatrix id σ).row := linearIndependent_rows_iff_isUnit.mpr hu
  exact LinearIndependent.of_comp (LinearMap.funLeft k k σ) height_bihomogeneous_le

variable (v : AbsoluteValue k ℝ) (ω : J → ℝ)

theorem integral_mul_shift_bound [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J) :
    v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ valuation_constant v A ω :=
  le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    (Finite.bddAbove_range _) σ

theorem valuation_constant_mul (g : Matrix (Fin r) (Fin r) k) (A : Matrix (Fin r) J k) :
    valuation_constant v (g * A) ω = v g.det * valuation_constant v A ω := by
  unfold valuation_constant
  rw [Real.mul_iSup_of_nonneg (v.nonneg _)]
  congr 1
  ext σ
  have hs : (g * A).submatrix id σ = g * A.submatrix id σ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hs, det_mul, map_mul, mul_assoc]

theorem weighted_minor_eq_det_mul_prod_or_zero [Fintype J] (A : Matrix (Fin r) J k) :
    (∃ σ : Fin r → J, valuation_constant v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ valuation_constant v A ω = 0 := by
  rcases isEmpty_or_nonempty (Fin r → J) with h | h
  · exact Or.inr (Real.iSup_of_isEmpty _)
  · obtain ⟨σ, hσ⟩ :=
      exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    exact Or.inl ⟨σ, hσ.symm⟩

theorem one_le_valuation_scale (A : Matrix (Fin r) J k) : 1 ≤ valuation_scale v A ω :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (le_max_left _ _)

theorem valuation_constant_pos [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) (hω : ∀ j, 0 < ω j) :
    0 < valuation_constant v A ω := by
  obtain ⟨σ, hσ⟩ := exi_129 A h
  exact (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => hω (σ j))).trans_le (integral_mul_shift_bound v ω A σ)

end AbsoluteValueIndependence

open AbsoluteValueIndependence in
theorem subset_index_embedding : absolute_value_compatibility_10 := fun _ _ _ _ _ A =>
  ⟨⟨exi_129 A, fun ⟨σ, h⟩ => linear_independent_of_eval_det_ne_zero A σ h⟩,
    fun v ω _ => ⟨fun g => valuation_constant_mul v ω g A, integral_mul_shift_bound v ω A, one_le_valuation_scale v ω A, weighted_minor_eq_det_mul_prod_or_zero v ω A,
      valuation_constant_pos v ω A⟩⟩

end w_arith.ValuedFieldExtensions_5.RingExpr
