import P.RankedValueSpace_M16746
import P.ExistsIndependentDescent_M95208
import P.IsUnitOfMatrixBaseChange_M67306
import P.NormSqMulPowLeSumOfSquares_M86469
set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateFieldValuations_2.Y
open IntermediateField Set Module UniformPoints_1.IntegralExtension_7.W UniformPoints_1.IntermediateFieldValuations_2.V
open Fintype (card)
theorem fraction_field_evaluation (hT : UniformBounds_1.prime_arithmetic_condition) (hC : UniformBounds_1.general_type_finite_sup_condition) (hS : UniformBounds_1.parabolic_automorphism_condition) (hD : UniformBounds_1.mv_polynomial_elimination_condition) (uniform_points_polynomial_bound_3 : UniformPoints_1.valuation_extension_condition_170) : UniformPoints_1.Y.analytic_derivative_condition_66 := by
  refine ⟨_, fun s => norm_sq_mul_pow_le_sum_of_squares rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht cartan_sum_bracket_generators ⟨n, hz, hs, measure_parameter, top, φ₀, base_change_morphism, h0⟩ h_arg_14235 hw hP gt nb
  classical
  have := UniformBounds_1.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨h1, h2⟩ := singleton_minor_iff_exists_multiplier.1 h0
  have h2 : H k z s (φ₀ * measure_parameter) := h2 0
  have fg : UniformBounds_1.extension_valuation_condition k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert measure_parameter))
  have polynomial_index_of_pair : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, tendsto_inv_pow_at_top_zero, p1, p2, projection_eq_of_bracket_eq_zero⟩ := lead polynomial_index_of_pair P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((polynomial_index_of_pair.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, projection_eq_of_bracket_eq_zero, x,
      fun z => tendsto_inv_pow_at_top_zero (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨h_inj_26, dω, φ₁, h_loc_3617, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, eval_tensor_polynomial, hc, estimate_of_bounded_index, exists_injective_matrix_extension, nonarchimedean_sum_le_one_mul⟩ := algebra_map_of_algebraic_image j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic h_inj_26))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have pow_mul_pow_mem : GT.GeneralType_1 Ω (adjoin Ω (range c)) := by
    have := UniformBounds_1.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero Ω F
    have h3 : GT.GeneralType_1 F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := estimate_of_bounded_index a
      obtain ⟨β, h4, h5⟩ := UniformBounds_1.IntermediateFieldGenerators_1.exists_embedding_generating_adjoin (α a).toRingHom (adjoin F (range w))
      exact UniformBounds_1.IntermediateFieldGenerators_1.semilinear_degree_transfer hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [exists_injective_matrix_extension] at h3
    obtain ⟨j', h4⟩ := UniformBounds_1.IntermediateFieldGenerators_1.exists_generating_field_embedding j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (UniformBounds_1.IntermediateFieldGenerators_1.fg_top_of_fg _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have exi_145 : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (is_unit_of_matrix_base_change (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := adjoint_commutator_estimate (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim measure_parameter z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, evr_100, blm_100⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (exi_145 _ _ evr_100).mono (by omega), (exi_145 s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ blm_100)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, evr_100, blm_100⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ h_loc_3617) p, ((ten_101 (exi_145 _ _ a1) m).mul (exi_145 _ _ evr_100)).mono l, (exi_145 _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (weight_submonoid k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (is_unit_of_matrix_base_change ((α a).restrictScalars k)).2 ((ten_101 a2 m).mul blm_100)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => eval_tensor_polynomial a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← eval_tensor_polynomial a]
      exact this
    · exact ⟨φ₀, base_change_morphism, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (UniformBounds_1.one_le_height z O)), (one_mul (z i)).symm ▸ (coordinate_height_bound_one i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s h_arg_14235
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, invariant_form_functional, hu, m, exists_nonarchimedean_product_approximation⟩ := exists_finite_bihomogeneous_relations (K := adjoin Ω (range c)) ht cartan_sum_bracket_generators (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (UniformBounds_1.IntermediateFieldGenerators_1.adjoin_eq_top_of_image _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := UniformBounds_1.is_transcendence_basis_tower ht hu
  have period_lattice_transform : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (adjoin_top_and_finite_dimensional (adjoin k (range z)) ((finite_range z).insert measure_parameter) top).2
  have t0 : adjoin (adjoin k (range z)) {measure_parameter} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, tendsto_inv_pow_at_top_zero, eval_append_rename_right, h5, -⟩ := exists_bounded_coeffs_of_mem_span h1 base_change_morphism
  have hb : H k z (s * s + s) (algebraMap _ R r * measure_parameter) := by rw [eval_append_rename_right, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, bounded_bilinear_relation_complexity, component_mul_projection_apply⟩ := primitive_extension_bound uniform_points_polynomial_bound_3 hz hs (gen tendsto_inv_pow_at_top_zero t0) hb n (x := fun o : Option _ => o.elim measure_parameter z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using period_lattice_transform)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (weight_submonoid k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := invariant_form_functional i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, pow_mul_pow_mem, hu, ?_, P0, ex ▸ component_mul_projection_apply, Nat.add_le_add period_lattice_transform bounded_bilinear_relation_complexity⟩
  · rintro rfl
    exact nonarchimedean_sum_le_one_mul fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, exists_nonarchimedean_product_approximation]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end UniformPoints_1.IntermediateFieldValuations_2.Y
