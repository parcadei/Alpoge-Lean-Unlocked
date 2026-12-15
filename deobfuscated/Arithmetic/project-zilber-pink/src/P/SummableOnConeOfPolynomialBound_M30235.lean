import P.PeriodGrowthBounds_M06183
import P.AlgebraicIndependentOfAdjoinEqTop_M82530
import P.OrthogonalMatrixSplitting_M44864
import P.EvalEqZeroOfMappedThetaVanishing_M81562

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.BoundedMatrixComparison
open Matrix MvPolynomial finite_scale_index NumberFieldPolynomials_5 PolynomialMethods.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R) (n : Fintype.card ι ≤ R) (h : bounded_automorphy_condition R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, ZeroFreePolydisc (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : ScaleDominates (det_102 definable_vector_combination) (Fintype.card ι) 0 := ⟨n⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 definable_vector_combination) h).comp
  have := ((box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing Unit ι (A 1 R) (fun p => Z p.2) () (exi_138 definable_vector_combination) (bound_of_contains_special_linear definable_vector_combination _) (polynomial_sum_range_bound n) (bounded_relation_estimate definable_vector_combination)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [iterate_bound_add] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : siegel_family_number_field_valuation_condition := fun κ τ _ _ Z u R definable_vector_combination n h c ⟨P, p0, p1⟩ => by
  have : ScaleDominates (det_102 definable_vector_combination) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : ScaleDominates (det_102 definable_vector_combination) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 definable_vector_combination) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (exi_138 definable_vector_combination) (polynomial_sum_range_bound (by omega)) (bounded_relation_estimate definable_vector_combination) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq iterate_bound_add)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact power_series_map_of_derivations (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem summable_on_cone_of_polynomial_bound : exists_zero_free_coordinate_polynomials := fun Ω _ _ N valuation_filtration_piece _ ι _ G b Z R j P Q definable_vector_combination n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, normalized_differential_coordinate_relations valuation_filtration_piece G b P Q ↔ eval (fun t => valuation_filtration_piece.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * tendsto_diagonal_of_uniform valuation_filtration_piece a (G t) = ∑ r, aeval G (Q t r) * tendsto_diagonal_of_uniform valuation_filtration_piece a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G valuation_filtration_piece.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := exi_138 (j := 10) definable_vector_combination
  obtain ⟨P', Q', u, x0, x1⟩ := auxiliary_polynomial_substitution_1 (𝓕 := {f : MvPolynomial ι ℂ // ZeroFreePolydisc (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (exi_138 (j := 1) B) (polynomial_sum_range_bound (polynomial_sum_range_bound (by omega))) (polynomial_sum_range_bound (polynomial_sum_range_bound (by omega))) (polynomial_sum_range_bound (polynomial_sum_range_bound (by omega))) (PolynomialMethods.K.P.expression_bound_condition_mono h (polynomial_sum_range_bound (polynomial_sum_range_bound le_rfl)))
    (fun t => exists_uniform_power_bound_1 (a0 t) (polynomial_sum_range_bound (polynomial_sum_range_bound le_rfl))) (fun f t => AckermannBounds_1.closed_projective_embedding_mono (estimate_le_of_index_le.period_mul_vec_eq_zero f.2.1 (PolynomialMethods.K.P.exists_rescaled_parameter_bounds B) t) (((det_102 B).optional_place_transition 0 4).trans (special_linear_bound_aux B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (exists_local_pairing_coordinates valuation_filtration_piece c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [iterate_bound_add, iterate_bound_add] at u
  exact ⟨P', Q', ⟨AckermannBounds_1.closed_projective_embedding_mono u.1 (level_bound_mono (by decide)), fun t r => AckermannBounds_1.closed_projective_embedding_mono (u.2 t r) (level_bound_mono (by decide))⟩, pj.2 ⟨x0, fun t a =>
    derivative_of_vanishing_curve valuation_filtration_piece c hG d (fun J k f => gen definable_vector_combination (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end PolynomialMethods.weight_submonoid.BoundedMatrixComparison
