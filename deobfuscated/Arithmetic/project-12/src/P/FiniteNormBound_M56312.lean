import P.GradedOperatorExpansion_M88889
import P.ValuationSubLtOneOfLtOne_M31325
import P.DerivEqSumOfWeightedSum_M42387
import P.NeZeroAndLtOneOfOrderOne_M85374

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic.eval_optional_coordinate w_arith.ValueGroupArithmetic.satisfies_lie_constraints w_arith.ValueGroupArithmetic.filtration_degree_additivity w_arith.ValueGroupArithmetic.bounded_integral_lie_matrix_realization w_arith.ValueGroupArithmetic.AdmissibleHeightParameters

theorem finite_norm_bound_9 : interval_quotient_of_residue_derivation_data := by
  intro K F _ _ _ _ _ _ D a la h2
  show AdmissibleScale D → ResidueDerivationData D a la → SubobjectIntervalQuotient D a la
  intro hW hs G μ κ π frame_residual mixed_anticommutator_eq_scaled_delta hG hμ hμ1 hsi h_ne_zero_863 hκ hy0 hy1 exists_bounded_automorphy_factor_1
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.exists_local_modular_solution.mat_109 1 3 (by decide)
    intro h; apply this
    rw [exi_101, hs.one, Derivation.map_one_eq_zero, h]; ring
  have exc_101 : a 1 ≠ 0 := hs.exists_local_modular_solution.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * EquivariantDomainFamily.m768693 D δ a 3 / algebraMap K F la - frame_residual) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * EquivariantDomainFamily.m768693 D δ a 1) / (a 1 * algebraMap K F la) - mixed_anticommutator_eq_scaled_delta) / algebraMap K F π
  let base : Set F := {1, a 1, frame_residual, mixed_anticommutator_eq_scaled_delta} ∪ Set.range a ∪ Set.range (fun weighted_polynomial_degree : Fin 4 × Fin 4 => exists_coordinate_slice_degree_lt_three D a la weighted_polynomial_degree.1 weighted_polynomial_degree.2) ∪
    Prod.snd '' G
  let valuation_monomial_lt_comparison : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun weighted_polynomial_degree : Fin 4 × Fin 4 => exists_coordinate_slice_degree_lt_three D a la weighted_polynomial_degree.1 weighted_polynomial_degree.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (valuation_monomial_lt_comparison δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, uniform_point_valuation_bound, hcov, hlast⟩ := hW base valuation_monomial_lt_comparison hbf htf
  have hN : ∀ x, LocalBasisConditions K (C.S x).wei_121 := fun x => (uniform_point_valuation_bound x).2
  have hc : ∀ x, LevelSeven_1.direction_set_condition_1 (C.S x) ∅ := fun x => (uniform_point_valuation_bound x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have harnack_imaginary_part : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, exists_coordinate_slice_degree_lt_three D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : frame_residual ∈ base ∧ mixed_anticommutator_eq_scaled_delta ∈ base := ⟨by simp [base], by simp [base]⟩
  have h_loc_1919 : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have h_loc_10696 : ∀ δ, a 1 ∈ valuation_monomial_lt_comparison δ ∧ (a 1)⁻¹ ∈ valuation_monomial_lt_comparison δ := fun δ => ⟨by simp [valuation_monomial_lt_comparison], by simp [valuation_monomial_lt_comparison]⟩
  have hcov' : ∀ w ∈ ValuationIntegralityCriterion K (a 1), ∃ x, (C.S x).wei_121.IsEquiv w := fun w hw =>
    hcov (a 1) harnack_imaginary_part 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := regular_parameter_criterion C core hN h1 harnack_imaginary_part (fun δ => (h_loc_10696 δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, Inv_100 C Y (a 1) 3 θ ∧ Inv_100 C Y' (a 1) 3 θ :=
    ValuationNorm.small_parameter_norm_estimate C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(h_loc_10696 δ).1, (h_loc_10696 δ).2, by simp [valuation_monomial_lt_comparison], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [valuation_monomial_lt_comparison, Y], by simp [valuation_monomial_lt_comparison, Y']⟩
  have exists_chain_preimage : ∀ z : C.V, ¬ valuation_vector_condition C (a 1) z → eta_100 ((C.S z).wei_121 (a 1)) = 0 → ∀ d, sum_109 ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) exc_101 (fun ⟨p, q⟩ => hz (place_bound_reduction _ (hN z) p q)) h0 d, order_one_of_is_big_o]
  have hsG : ∀ x, valuation_vector_condition C (a 1) x → (C.S x).wei_121 (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := MatrixValuation_4.valuation_specialization (C.S x) hx hs h2 hμ hμ1 hsi h_ne_zero_863 hκ hπ frame_residual mixed_anticommutator_eq_scaled_delta
    have hs1 : (C.S x).wei_121 ((algebraMap K F κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact exists_bounded_automorphy_factor_1 _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) / algebraMap K F π -
      ((algebraMap K F κ * eval_product_coeff_relation a ^ 2 * exists_coordinate_slice_degree_lt_three D a la 0 2 / 2 - a 1 ^ 7 * frame_residual - mixed_anticommutator_eq_scaled_delta) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := invariant_siegel_family_comparison hF hF' hθ exc_101 harnack_imaginary_part exists_chain_preimage hx0 hsG
  refine ⟨valuation_comparison_of_linear_forms hc hcov' ⟨x0, hx0⟩, val_111 core hN hc hcov' ⟨x0, hx0⟩ G hD h1 harnack_imaginary_part h_loc_1919
    (fun δ => ⟨(h_loc_10696 δ).1, (h_loc_10696 δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    negative_parameter_weight_bound hN hc hcov' ⟨x0, hx0⟩ hF hθ exc_101 harnack_imaginary_part (fun δ => by simp [valuation_monomial_lt_comparison]) (fun δ => by simp [valuation_monomial_lt_comparison])
      (fun z => (hb z).1) hlast,
    negative_parameter_weight_bound hN hc hcov' ⟨x0, hx0⟩ hF' hθ exc_101 harnack_imaginary_part (fun δ => by simp [valuation_monomial_lt_comparison]) (fun δ => by simp [valuation_monomial_lt_comparison])
      (fun z => (hb z).2) hlast,
    fun x => MatrixValuation_4.valuation_specialization (C.S x.1) x.2 hs h2 hμ hμ1 hsi h_ne_zero_863 hκ hπ frame_residual mixed_anticommutator_eq_scaled_delta⟩

end w_arith.ValueGroupArithmetic
