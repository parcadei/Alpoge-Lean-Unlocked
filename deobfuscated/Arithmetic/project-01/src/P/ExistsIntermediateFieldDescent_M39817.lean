import P.HomogeneousGradientEstimate_M24009
import P.PolynomialBoundOfAbsoluteEstimates_M92993

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.AlgebraicIndependence_1
open MvPolynomial IntermediateField Set UniformPoints_1.FieldOfDefinition
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {infinite_place_bounds_1 : Fin C → F} {h_loc_13854 : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem smooth_mollifier_commutator_deriv_bound (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ infinite_place_bounds_1) i ∈ W := by
  have := W.algebraMap_mem (infinite_place_bounds_1 i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem exists_quartic_duplication_matrix (up : UniformPoints_1.SubobjectUltraproduct) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {h_loc_230 : Fin s ⊕ Fin r → K₀} (complex_coordinates_belong_to_neighborhood : adjoin F (range h_loc_230) = ⊤) (adjoin_bound_of_polynomial_relation : bounded_transcendence_basis_and_generators m (algebraMap F k ∘ infinite_place_bounds_1) (iL ∘ h_loc_13854) j (iK ∘ h_loc_230) f) : ∃ f₀, bounded_transcendence_basis_and_generators m infinite_place_bounds_1 h_loc_13854 j₀ h_loc_230 f₀ := by
  obtain ⟨top, tb, ind, hy, valuation_eq_uniformizer_pow_2⟩ := adjoin_bound_of_polynomial_relation
  choose f₀ lie_generators_eq_smul using fun o => normalized_power_in_adjoin (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (smooth_mollifier_commutator_deriv_bound _) fun i => ⟨h_loc_230 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (lie_generators_eq_smul o)).symm
  have hy₀ : IrreducibleChartCriterion m (algebraMap F L₀ ∘ infinite_place_bounds_1) h_loc_13854 (j₀ ∘ h_loc_230) (j₀ ∘ f₀) := irreducible_chart_of_comp (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ infinite_place_bounds_1 = algebraMap k L ∘ algebraMap F k ∘ infinite_place_bounds_1 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ h_loc_230 = j ∘ iK ∘ h_loc_230 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have h_loc_6807 : IsTranscendenceBasis F (h_loc_230 ∘ .inr) := transcendence_basis_of_algebraic_generators (algebraic_independent_of_comp (K := k) iK tb.1) complex_coordinates_belong_to_neighborhood fun o =>
    algebraic_of_polynomial_data (y := Sum.elim (algebraMap F K₀ ∘ infinite_place_bounds_1) (h_loc_230 ∘ .inr)) ((SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.hypersurface_bound_of_jacobian (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ infinite_place_bounds_1 = algebraMap F L₀ ∘ infinite_place_bounds_1 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (infinite_place_bounds_1 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : UniformBounds_1.IndependentTriple k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans h_loc_6807.cardinalMk_eq_trdeg⟩
  have h_loc_8936 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := algebraic_independent_of_comp (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  exact ⟨f₀, complex_coordinates_belong_to_neighborhood, h_loc_6807, h_loc_8936, hy₀, fun o p => valuation_eq_uniformizer_pow_2 o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem exi_145 (up : UniformPoints_1.SubobjectUltraproduct) {η : Fin s ⊕ Fin r → K} (adjoin_bound_of_polynomial_relation : bounded_transcendence_basis_and_generators m (algebraMap F k ∘ infinite_place_bounds_1) (iL ∘ h_loc_13854) j η f) : ∃ (W : IntermediateField F L₀) (h_loc_230 : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    bounded_transcendence_basis_and_generators m infinite_place_bounds_1 h_loc_13854 W.val h_loc_230 f₀ ∧ (∀ o, iL (h_loc_230 o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ eval_eq_zero_of_mapped_theta_vanishing F h_loc_230 ↔ map (algebraMap F k) P ∈ eval_eq_zero_of_mapped_theta_vanishing k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => normalized_power_in_adjoin (adjoin_bound_of_polynomial_relation.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (smooth_mollifier_commutator_deriv_bound _) fun i => ⟨h_loc_13854 i, rfl⟩)
  obtain ⟨W, h_loc_230, rfl, complex_coordinates_belong_to_neighborhood⟩ : ∃ (W : IntermediateField F L₀) (h_loc_230 : Fin s ⊕ Fin r → W), η₁ = W.val ∘ h_loc_230 ∧ adjoin F (range h_loc_230) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := factorial_mem_prime_of_log_norm_bound (iL.comp W.val) (j.restrictScalars F) complex_coordinates_belong_to_neighborhood fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ h_loc_230 := funext fun o => j.injective ((e o).symm.trans (hj (h_loc_230 o)).symm)
  obtain ⟨f₀, d⟩ := exists_quartic_duplication_matrix (j := j) iL up iK W.val (fun a => (hj a).symm) complex_coordinates_belong_to_neighborhood adjoin_bound_of_polynomial_relation
  refine ⟨W, h_loc_230, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval h_loc_230 P = 0 ↔ aeval (iK ∘ h_loc_230) (map (algebraMap F k) P) = 0
  rw [aeval_map_comp, _root_.map_eq_zero iK]

theorem uniform_points_of_subobject_ultraproduct (up : UniformPoints_1.SubobjectUltraproduct) : UniformPoints_1.collision_criterion_descent := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l adjoin_bound_of_polynomial_relation => ?_⟩
  obtain ⟨F, _, _, cl, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, matrix_reduction_of_auxiliary_bounds, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose infinite_place_bounds_1 h_loc_24655 using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ infinite_place_bounds_1 i := funext fun i => funext fun t => (h_loc_24655 i t).symm
  obtain ⟨L₀, _, _, iL, h_loc_13854, rfl, -, h_arg_10590⟩ := gen F ξ
  choose W₀ h_loc_230 f₀ d₀ e₁ e₂ e₃ using fun i => exi_145 iL up (adjoin_bound_of_polynomial_relation i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r h_loc_13854 W₀ infinite_place_bounds_1 h_loc_230 f₀ (exists_map_of_aeval_eq_zero_iff L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (h_loc_230 i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((adjoin_bound_of_polynomial_relation i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end UniformPoints_1.AlgebraicIndependence_1
