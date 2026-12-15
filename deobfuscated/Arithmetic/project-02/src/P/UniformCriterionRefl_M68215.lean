import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512
import P.UniformCriterionIffCongruent_M26108

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.PrimeLocalAnalysis
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace prime_exponent_bound

private theorem estimate_double_weights_zero {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S (sum_weights a a) 0 = √2 * g_of_lefschetz_and_symmetric_operators S a 0 := by
  unfold g_of_lefschetz_and_symmetric_operators map_111
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_weights, sum_100]
  ring

private theorem uniform_criterion_refl {τ : Type} [Fintype τ] (Z : τ → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

private theorem projective_direction_block_sum {A : MaskedCoefficientBounds} {𝒜 𝒜' σ σ' : Type} (P : A.IntegralFieldRealization) (w : σ → 𝒜 → A.Pol_101)
    (w' : σ' → 𝒜' → A.Pol_101) (hw : projective_direction_relation P w) (hw' : projective_direction_relation P w') : projective_direction_relation P (block_sum_weights w w') := by
  unfold projective_direction_relation IntegralDifferentialBasis at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ))
    (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, block_sum_weights]

private theorem block_sum_weights_inr {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => split_weights w α ∘ Sum.inr) =
      block_sum_weights (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem projective_direction_right {A : MaskedCoefficientBounds} {𝒮 𝒜 σ : Type} (P : A.IntegralFieldRealization) (w : σ → 𝒮 ⊕ 𝒜 → A.Pol_101)
    (h : projective_direction_relation P fun α => w α ∘ Sum.inr) : projective_direction_relation P fun α => split_weights w α ∘ Sum.inr := by
  rw [block_sum_weights_inr]
  exact projective_direction_block_sum P _ _ h h

private theorem projective_direction_of_block_weights {A : MaskedCoefficientBounds} {𝒮 𝒜 σ : Type} (P : A.IntegralFieldRealization) (w : σ → 𝒮 ⊕ 𝒜 → A.Pol_101)
    (h : projective_direction_relation P fun α => w α ∘ Sum.inr) : projective_direction_relation P (split_weights w) := by
  have h2 := projective_direction_right P w h
  unfold projective_direction_relation IntegralDifferentialBasis at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ)) (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem weight_map_compatible_with_inclusion {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    weight_map_compatible (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (split_weights w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, split_weights]

private theorem restrict_relation_to_right_summand {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    weight_map_compatible (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (split_weights w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, split_weights]

end prime_exponent_bound

theorem core_bound_holds_1 : prime_exponent_bound_of_height_transfer := by
  intro arithmetic_bound_condition_2 transfer scale_compatibility scale_condition_6 nnreal_estimate A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    int_109 h_loc_18809 h_le_8020 h_loc_18991 h_le_5518 hy hc
  obtain ⟨h_loc_7261, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, h_loc_531, h_arg_5258, -, -, h_arg_13280, -⟩ := w_arith.E.residue_measure_theorem
  obtain ⟨V, I'', h_arg_14042, hV⟩ := h_loc_531 (I₀ ∪ I) z
  have h_linIndep_45 : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset prime_measure_index) : Set prime_measure_index) := by
    rintro (s | α)
    · exact (h_le_8020 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (h_loc_18991 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_loc_16461 : CharZeroCoordinateData (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := h_arg_5258 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV h_arg_14042 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) h_linIndep_45 int_109 (fun _ => le_rfl)
      (by simp [thi_100])
    have h2 : CharZeroCoordinateData (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : CharZeroCoordinateData Z z 0 := hComp _ _ _ int_109 Function.Embedding.inr
  obtain ⟨g, h_loc_25116, hoff⟩ := h_arg_13280 Z V (I ∪ I'') 0
    (fun α => (h_loc_18991 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have h_loc_9123 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨h_loc_18809, h_arg_14042.mono_left Finset.subset_union_left⟩
  have h_le_267 : weighted_witt_matrix_condition I₀ g :=
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 h_loc_9123.symm (PrimeLocalAnalysis.FiniteMeasureModels.finite_coordinate_projection_depends_on I₀)
  have matrix_comparison_of_local_data : ∀ s, prime_power_lift_condition_reindex g (Z₀ s) = Z₀ s := fun s => PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 h_loc_9123.symm (h_le_8020 s)
  have h_loc_20367 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset prime_measure_index) : Set prime_measure_index) := by
    rintro (α | α)
    · exact (h_loc_18991 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have exists_uniform_rank_threshold : ∀ {τ : Type} [Fintype τ] (X : τ → augmented_index_sum), permute_configuration 1 X = X :=
    fun X => funext fun _ => PrimeLocalAnalysis.FiniteSetMeasure.residue_reindex_one _
  have hQ : c ≤ K.Q ^ 200 := by
    have h_le_2297 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)
    omega
  have exists_bihomogeneous_coordinates := nnreal_estimate K hK
  have h_loc_5326 : K.sequence_level_condition c (g • y) := (exists_bihomogeneous_coordinates.mv g y h_loc_7261.1).2.2.1 c h_loc_7261
  have ht := transfer K.S y (g • y) (exists_bihomogeneous_coordinates.low c y h_loc_7261 hQ) (exists_bihomogeneous_coordinates.low c (g • y) h_loc_5326 hQ)
  refine ⟨g, V, I ∪ I'', h_le_267, h_loc_9123, h_loc_20367, fun P => prime_exponent_bound.projective_direction_right P w (h_le_5518 P), h_loc_16461, ⟨?_, ?_⟩,
    prime_exponent_bound.estimate_double_weights_zero K.S a⟩
  · have h := exists_bihomogeneous_coordinates.box c c y (g • y) h_loc_7261 h_loc_5326 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (arithmetic_bound_condition_2 K.S).mono ((arithmetic_bound_condition_2 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.prime_density_constant_le, hK.first_scale_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := prime_exponent_bound.projective_direction_of_block_weights P w (h_le_5518 P)
      have mk := scale_condition_6 K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.weighted_realization_estimate P (Sum.elim Z₀ (Sum.elim Z V)) (split_weights w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : cont_diff_at_complex_linear_apply (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 int_109.1
          (by rw [exists_uniform_rank_threshold, happ]; exact prime_exponent_bound.uniform_criterion_refl _) (prime_exponent_bound.weight_map_compatible_with_inclusion w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.weighted_realization_estimate P (Sum.elim Z₀ (Sum.elim Z V)) (split_weights w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g (Sum.elim Z₀ Z))
            (cont_diff_at_complex_linear_apply (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have exi_115 : (fun ω => ∃ β, permute_configuration g (Sum.elim Z₀ Z) β ω ≠
              cont_diff_at_complex_linear_apply (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, permute_configuration g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (matrix_comparison_of_local_data s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold uniform_polynomial_criterion
          rw [exi_115]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 int_109.1 h_loc_8203 (prime_exponent_bound.restrict_relation_to_right_summand w)
        simpa only [sub_zero] using this
      have hL : K.S.weighted_realization_estimate P (Sum.elim Z₀ (Sum.elim Z V)) (split_weights w)
          (sum_weights a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((scale_compatibility K.S P (split_weights w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.weighted_realization_estimate P (Sum.elim Z₀ (Sum.elim Z V)) (split_weights w)
          (sum_weights (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((scale_compatibility K.S P (split_weights w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (scale_condition_6 K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.trdeg_of_independent_coordinate_polynomials hR' hd
      have hw : sum_weights a (0 : σ × Fin n → ℝ≥0) + sum_weights 0 a = sum_weights a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [sum_weights]
      rw [hw] at hsum
      exact (scale_condition_6 K.S P _ _ _ _ _ _ hP hsum).mab_100 _ _ _
        (by rw [dist_self]; linarith [hK.valuation_bound_le_one]) le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
