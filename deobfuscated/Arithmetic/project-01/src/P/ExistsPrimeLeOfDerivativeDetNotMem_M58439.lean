import P.InseparableResidueComparison_M45289
import P.PowMulMemOfSpanMulLe_M71501

noncomputable section

open MvPolynomial IntermediateField SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map

namespace ProjectiveVarieties_1.E

namespace dominates_ackermann
open SmoothHypersurfaces_1.EffectiveForm_1.curve_critical_locus_bound

theorem exists_prime_le_of_derivative_det_not_mem (o : ReductionAndAtlasHypotheses) (gi : cone_transform_iff_weighted_fiber_estimates) (integral_and_residue_independent : field_valuation_estimate) (D : ModularDivisibilityData) (h : ∀ e, WeightedFiberEstimate D.n D.d D.a D.b e D.G)
    (c : coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : Fin D.T → K) (F : matrix_coordinate_polynomial D.s D.N K),
      D.y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ ∧ analytic_germ_comparison_1 D.G = map (algebraMap K ℂ) F ∧ cone_transform_condition D.n D.d D.a D.b F ∧
        ∀ O : ValuationSubring K, Set.range z ⊆ O → extension_height_condition (D.N - (D.n + 1)) D.d O F := by
  obtain ⟨K, _, _, _, z, e, top⟩ := SmoothHypersurfaces_1.EffectiveForm_1.curve_critical_locus_bound.gen D.y
  have sub : ∀ O : ValuationSubring K, Set.range z ⊆ O → exists_uniform_residue_bound D.y ⊆ algebraMap K ℂ '' O := fun O l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, O.zero_mem, map_zero _⟩, ⟨z i, l ⟨i, rfl⟩, (congrFun e i).symm⟩]
  obtain ⟨F, hF⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := analytic_germ_comparison_1 D.G)).2 fun a m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact Set.image_subset_range _ _ (sub ⊤ (fun _ _ => ValuationSubring.mem_top _) (c.1 α))
  have g := (gi _ _ _ _ _ _ D.G (h 0).2.1).2 h
  rw [← hF] at g c
  replace g := ((o.finite_field_condition_2 _ _ _ _ _ _ K F).2 ℂ _).1 g
  exact ⟨K, _, ‹_›, _, z, F, e, top, hF.symm, g, fun O l =>
    ⟨F, 1, (integral_and_residue_independent _ _ _ _ _ K ℂ _ F g.multiadditive_extension).2 O _ (sub O l) c, (o.matrix_action_on_polynomial _ _ _ _).1.symm⟩⟩

theorem mat_109 (o : ReductionAndAtlasHypotheses) (sz : Sized_1) {s N p : ℕ} {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype ι] {z : ι → K}
    (top : adjoin ℚ (Set.range z) = ⊤) {F : matrix_coordinate_polynomial s N K} {τ : Fin p → K} {g : GL (Fin N) (AlgebraicClosure K)}
    {_ : Algebra ℚ (AlgebraicClosure K)} (ga : ∀ α, IsAlgebraic (adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) :
    ∀ᶠ b in atTop, TranslatedFrame b (map (algebraMap K ℂ) F) (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ τ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ :=
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : matrix_action_on_polynomial (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (matrix_action_on_polynomial g.val (map (algebraMap K _) F)) := by
    rw [((o.matrix_action_on_polynomial _ _ _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (hypersurface_bound_of_jacobian (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ pow_mul_mem_of_span_mul_le (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range
    (p := fun c => ∀ᶠ b in atTop, NaturalScalarFamilyCondition b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
      ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (hypersurface_bound_of_jacobian ψ (fun a => hψ ▸ pow_mul_mem_of_span_mul_le ψ a.2) (ga α))).1)
  filter_upwards [a1, a2] with b u v
  exact ⟨g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩

end dominates_ackermann

theorem chain_completeness_of_polynomial_bounds : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → field_valuation_estimate → polynomial_coefficient_condition_2 → MonotoneChainCompleteness modular_divisibility_condition := by
  intro o e gi integral_and_residue_independent ⟨hm, cl, fib, trace_mul_nilpotent_eq_zero⟩ D
  by_cases h : ∀ e, WeightedFiberEstimate D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ D.b = 0) ∧ coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, specialize_coefficients, top, upper_half_plane_twist, exists_iterate_stable_prime_subset, mod⟩ := dominates_ackermann.exists_prime_le_of_derivative_det_not_mem o gi integral_and_residue_independent D h c.2
  rw [c.1.2] at exists_iterate_stable_prime_subset
  obtain ⟨c', θ, mul_idempotent_both, tor⟩ := hm D.a c.1.1 D.N D.n D.d (PairedCoordinateIndices D.s D.N D.d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, definable_formula_forall_of_reindex, pair_eq_code_of_equality, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 mul_idempotent_both ℚ K F {Set.range z} ((hC K F).2 exists_iterate_stable_prime_subset) (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((trace_mul_nilpotent_eq_zero _ K p m z τ f top definable_formula_forall_of_reindex pair_eq_code_of_equality fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (dominates_ackermann.mat_109 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [specialize_coefficients, upper_half_plane_twist]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

end ProjectiveVarieties_1.E
