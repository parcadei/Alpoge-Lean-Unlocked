import P.WeightedIrreducibilityBounds_M55354
import P.ExistsUniformLocalOscillationBound_M88464
import P.HomogeneousRelationsChangeBasis_M28560
import P.AlgebraicRelationOfCofiniteSpecializat_M12038
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ArithmeticFunctionFamilies
open IntermediateField GT ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set Module UniformBounds_1 UniformBounds_1.DifferentialFieldExtensions
open Fintype (card)
open DynamicalSetting_1 (base_field)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem exists_orthogonal_decomposition_with_bounds (h : Ari_100 k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), OrthogonalTripotentDecomposition z D ∧ ∃ u ≠ 0, PairedRepresentationBounds D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, ValuationCoordinates.tripotent_decomposition_congr_1 f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, tez_100, twm_100⟩ := (hu O o).mono (inv_anti₀ (dot_one_pos_of_nonneg (z ∘ ε) O) (log_height_monomials_le_1 (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => tez_100 _, by rwa [ValuationCoordinates.eval_complexity_reindex_1]⟩
theorem exists_aut_filtered_model_lift {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ ThetaAdditionLaw D l) (b : ∀ i, c * x i ∈ ThetaAdditionLaw D l) : PairedRepresentationBounds D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, h_ne_zero_720, e⟩ := exists_valuation_eq_height x O
  have h : c * β ∈ ThetaAdditionLaw D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (mem_valuation_submodule_iff.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ h_ne_zero_720] at this
theorem exists_generators_and_derivations (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) [CharZero k] [Algebra base_field k] (q : extension_valuation_condition base_field k) (analytic_at_of_local_condition : 0 < l) (h : Ari_100 k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    OrthogonalTripotentDecomposition (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ ThetaAdditionLaw D L ∧ (∀ i, c * x i ∈ ThetaAdditionLaw D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := exists_orthogonal_decomposition_with_bounds h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := exists_primitive_residue_multiple _ (homogeneous_descent_of_ratio_generation k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ ThetaAdditionLaw D l := mem_valuation_submodule_iff.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (one_le_height _ _))
  have b : ∀ i, z i * u ∈ ThetaAdditionLaw D l := fun i => mem_valuation_submodule_iff.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (log_height_le_of_comparison _ _ i) (dot_one_pos_of_nonneg _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, theta_addition_law_mul a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact theta_addition_law_mul a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact theta_addition_law_mul (b _) hs
theorem uniform_points_of_valuation_bound (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) : UniformPoints_1.induction_bound_of_local_valuations := by
  rintro ⟨C, tot_100, hC⟩ ⟨B, coordinate_transform, hB⟩
  obtain ⟨F, cF, hF⟩ := algebraic_relation_of_cofinite_specializations tot_100 coordinate_transform
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, exists_bezout_on_zero_locus, residue_approximation_of_discrete_norm, derivative_transformed_section, exists_monic_division_degree_bound⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ Ari_100 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (uniform_algebra_bounds_of_dehomogenization k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (uniform_algebra_bounds_of_dehomogenization k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨analytic_at_of_local_condition, lv⟩, exi_136⟩ : ∃ l, (0 < l ∧ Ari_100 k K l) ∧ ∀ l', 0 < l' ∧ Ari_100 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := exists_orthogonal_decomposition_with_bounds lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : eval_complexity_bound D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine arithmetic_family_of_dvd_1 uniform_algebra_bounds_of_dehomogenization lv (exists_monic_division_degree_bound l analytic_at_of_local_condition ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := exists_generators_and_derivations homogeneous_descent_of_ratio_generation q analytic_at_of_local_condition lv e
  obtain ⟨μ, mu_ne_zero, m1, dot_product_singleton_words⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at residue_approximation_of_discrete_norm derivative_transformed_section m1 t0
  by_cases v : ∀ b > 0, finrank k (ThetaAdditionLaw D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n exists_bezout_on_zero_locus x D L c n0 f top ?_ ⟨analytic_at_of_local_condition.trans_le lL, c0, exists_aut_filtered_model_lift hc hx, fun b exi_122 => ?_⟩ False.elim))
    · rcases lie_102 x _ _ (uniform_algebra_bounds_of_dehomogenization k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (theta_addition_pow_le _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (exi_138 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans derivative_transformed_section, p⟩
    · rw [Fintype.card_fin]
      exact (v b exi_122).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b residue_approximation_of_discrete_norm) n)
  · push Not at v
    obtain ⟨b, exi_122, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ mu_ne_zero _ _ (Nat.mul_pos t0 exi_122) (m1 b) v
    exact .inl (dot_product_singleton_words ((exi_136 l' ⟨p0, p2⟩).trans p1))
end UniformPoints_1.ArithmeticFunctionFamilies
