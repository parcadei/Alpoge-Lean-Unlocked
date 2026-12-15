import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsResidueSpecialization_M97777

set_option autoImplicit false

open SmoothHypersurfaces_1 ProjectiveVarieties_1.FiniteValuationBounds

namespace ProjectiveVarieties_1

theorem FiniteValuationBounds.map_sum_bilinear_columns {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι] {p : ℕ} (φ : A →+* B) (π : (ι → Fin p) → A)
    (v : ι → Fin p → A) : φ (sum_bilinear_columns_mul_transpose π v) = sum_bilinear_columns_mul_transpose (fun I => φ (π I)) fun i c => φ (v i c) := by simp only [sum_bilinear_columns_mul_transpose, map_sum, map_mul, map_prod]

theorem FiniteValuationBounds.exists_adjoin_coeffs_of_valuation_cover (ope_100 : translated_threshold_valuation_condition) {E H ι : Type} [Field E] [Algebra ℂ E] [Fintype H] [Fintype ι] [DecidableEq ι] {p n : ℕ} (A : Subalgebra ℂ E)
    [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation ℂ A A) (W : (A →ₐ[ℂ] ℂ) → ℝ) {κ : H → Type} [∀ h, Fintype (κ h)]
    (f : (ι → Fin p) → A) (M : H → Fin p → Fin p → A) (a : ∀ h, κ h → A) (b : H → A) (p0 : 0 < p) (fg : A.FG)
    (tb : IsTranscendenceBasis ℂ fun i => (τ i : E)) (du : ∀ i j, δ i (τ j) = if i = j then 1 else 0)
    (ex : ∀ i, ∃ D : Derivation ℂ E E, ∀ x : A, (δ i x : E) = D x) (chart_linear_comp_eq_transition : derivation_weight_bound δ W) {I₀ : ι → Fin p} (pair_eq_code_of_equality : (f I₀ : E) ≠ 0)
    (norm_sq_mul_pow_le_sum_of_squares : ∀ h (I : ι → Fin p), ∃ B : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, W φ * ‖sum_bilinear_columns_mul_transpose (fun I => φ (f I)) (fun q c => φ (M h (I q) c)) * φ (b h) ^ n‖ ^ 2 ≤
      B * ∑ β : Fin n → κ h, ‖∏ i, φ (a h (β i))‖ ^ 2) : ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over ℂ O → ∀ h,
      (∀ β, (a h β : E) ∈ O) → O.valuation (b h : E) = 1 → ∀ i (I : Fin m → Fin p), (tendsto_of_flat_valuation_transfer τ i : A) * sum_bilinear_columns_mul_transpose π (fun t c => (M h (I t) c : E)) ∈ O := by
  obtain ⟨c, hc⟩ : ∃ c : H × (ι → Fin p) → A, ∀ x, c x = sum_bilinear_columns_mul_transpose f (fun q => M x.1 (x.2 q)) * b x.1 ^ n := ⟨_, fun _ => rfl⟩
  have := Fintype.ofFinite {x // c x ≠ 0}
  obtain ⟨k, s, com_109, s0, hs⟩ := ope_100 ℂ E {x // c x ≠ 0} p A τ δ W (fun x => Fin n → κ x.1.1) (fun x β => ∏ i, a x.1.1 (β i)) (fun x => c x.1) p0 fg tb du ex chart_linear_comp_eq_transition
    fun x => ⟨x.2, (norm_sq_mul_pow_le_sum_of_squares x.1.1 x.1.2).imp fun B h φ => by
      have e : φ (sum_bilinear_columns_mul_transpose f fun q => M x.1.1 (x.1.2 q)) = sum_bilinear_columns_mul_transpose (fun I => φ (f I)) fun q c => φ (M x.1.1 (x.1.2 q) c) := map_sum_bilinear_columns (φ : A →+* ℂ) _ _
      simpa only [hc, map_mul, map_pow, map_prod, e] using h φ⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin k × ι)
  refine ⟨m, fun I => s * ∏ t, (f fun q => I (e (t, q)) : E), fun z => ?_, fun O exists_invariant_of_bounded_degree h ha wed_100 i I => ?_⟩
  · have := congrFun z fun l => I₀ (e.symm l).2
    simp only [Equiv.symm_apply_apply] at this
    exact mul_ne_zero s0 (Finset.prod_ne_zero_iff.2 fun _ _ => pair_eq_code_of_equality) this
  · rw [sum_bilinear_columns_mul_transpose, exists_joint_modular_model e s (fun I => (f I : E)) fun t c => (M h (I t) c : E)]
    refine pow_mul_mem_of_span_mul_le O com_109 (n := n) wed_100 _ fun t n0 => ?_
    have e1 : (c (h, fun q => I (e (t, q))) : E) = (∑ I' : ι → Fin p, (f I' : E) * ∏ q, (M h (I (e (t, q))) (I' q) : E)) * (b h : E) ^ n := by
      simp only [hc, sum_bilinear_columns_mul_transpose, MulMemClass.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_finsetProd]
    rw [← e1] at n0 ⊢
    obtain ⟨β, l⟩ := hs O exists_invariant_of_bounded_degree i ⟨_, fun z => n0 (congrArg Subtype.val z)⟩
    refine ⟨_, ?_, l⟩
    rw [SubmonoidClass.coe_finsetProd]
    exact prod_mem fun i _ => ha (β i)

section
variable {A J' H : Type} [CommRing A] [Algebra ℂ A] {σ : ValuativeRankOneBounds} {p : ℕ} {ϑ : indexed_valuation_space σ J'} {ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ}
  {δ : Fin p → Derivation ℂ A A} {G' : J' → is_polynomial_map σ.N' A} {P : CompatibleCoordinateModel σ A} {κ : Type} [Fintype κ] {M : Matrix (Fin p) (Fin p) A} {a : κ → A} {b : A}

theorem FiniteValuationBounds.valuation_comparison_of_linear_forms (cn : ∀ φ φ' : A →ₐ[ℂ] ℂ, ν (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ)) = ν (eval_eq_zero_of_aeval_eq_zero_of_indep (φ' : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ' : A →+* ℂ)))
    (fb : directional_valuation_estimate ϑ ν δ G' P M a b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : A →ₐ[ℂ] ℂ) (j : ℕ) (I : Fin j → Fin p),
      ‖coordinate_condition_iterate ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤ (C * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖ ^ 2 := by
  obtain ⟨n₀, hn⟩ : ∃ n₀, ∀ φ : A →ₐ[ℂ] ℂ, ν (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ)) = n₀ :=
    (isEmpty_or_nonempty (A →ₐ[ℂ] ℂ)).elim (fun e => ⟨0, e.elim⟩) fun ⟨φ⟩ => ⟨_, fun φ' => cn φ' φ⟩
  obtain ⟨C, hC⟩ := fb
  refine ⟨|C * (1 + n₀ ^ 2)|, abs_nonneg _, fun φ j I => (hC φ j I).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq ?_) (sq_nonneg _))⟩
  rw [hn, abs_pow, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun β _ => sq_nonneg ‖φ (a β)‖)]

variable {C B : ℝ} {τ : Fin p → A} (C0 : 0 ≤ C) (hC : ∀ (φ : A →ₐ[ℂ] ℂ) (j : ℕ) (I : Fin j → Fin p),
      ‖coordinate_condition_iterate ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤ (C * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖ ^ 2)
  (hB : ∀ φ : A →ₐ[ℂ] ℂ, ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ≤ B)
include C0 hC hB

theorem FiniteValuationBounds.exists_geometric_bound_of_generators {ι : Type} {y : ι → A} (t : Algebra.adjoin ℂ (Set.range y) = ⊤) (m1 : M = 1) (bu : IsUnit b) : ∃ (K : ℝ) (c : ℕ),
    ∀ (φ : A →ₐ[ℂ] ℂ) (R : ℝ) (j : ℕ) (I : Fin j → Fin p), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
      ‖coordinate_condition_iterate ϑ δ G' P φ fun i => Pi.single (I i) 1‖ ≤ (K * R ^ c) ^ (j + 1) := by
  obtain ⟨K, c, hK⟩ := first t a bu C0 B
  refine ⟨K, c, fun φ R j I r l => ?_⟩
  have e : (fun i => Pi.single (I i) 1 : Fin j → Fin p → ℂ) = fun i c => φ (M (I i) c) := funext fun i => funext fun c => by
    rw [m1, Matrix.one_apply, apply_ite φ, map_one, map_zero, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [e]
  exact hK φ R r l j _ _ ((le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))).trans (hB φ)) (hC φ j I)

theorem FiniteValuationBounds.weighted_norm_mul_le (gb : vector_family_size_laws_and_bound) {j ρ : ℕ} {W : (A →ₐ[ℂ] ℂ) → ℝ} {f : (Fin ρ × Fin j → Fin p) → A} {g : A} (li : CoordinateDerivationData ϑ δ G' P W f g)
    (I : Fin ρ × Fin j → Fin p) : ∃ B' : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → W φ * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ *
      ‖sum_bilinear_columns_mul_transpose (fun I => φ (f I)) (fun q c => φ (M (I q) c)) * φ b ^ (j * ρ)‖ ^ 2 ≤ B' * ∑ β : Fin (j * ρ) → κ, ‖∏ i, φ (a (β i))‖ ^ 2 := by
  refine ⟨ρ.factorial * (C ^ j * B) ^ ρ, fun φ n => ?_⟩
  have : Nonempty (Fin ρ) := ⟨⟨0, li.pos.1⟩⟩
  obtain ⟨t, ht⟩ := Finite.exists_max fun t : Fin ρ => ‖coordinate_condition_iterate ϑ δ G' P φ fun i c => φ (M (I (t, i)) c)‖
  have g1 := (gb ρ analytic_parameter_space_3 fun t => coordinate_condition_iterate ϑ δ G' P φ fun i c => φ (M (I (t, i)) c)).2.2.2 _ ht
  have g2 := (li.gram φ n).2 fun q c => φ (M (I q) c)
  exact theta_relations_of_base (fun β => φ (a β)) C0 (by positivity) (g2.trans_le g1) (hC φ j fun i => I (t, i)) (hB φ)
end

theorem FiniteValuationBounds.localized_indicator_weight_sub_eq (lp : bounded_valuation_extension_condition) (cont_diff_at_smul_fderiv_apply : intermediate_valuation_compatibility_1) {A A' J J' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [Fintype J] [Fintype J']
    {σ : ValuativeRankOneBounds} {p j ρ u u' : ℕ} {θ ϑ ν} {δ : Fin p → Derivation ℂ A A} {δ' : Fin p → Derivation ℂ A' A'} {G : J → is_polynomial_map σ.N A} {G' : J' → is_polynomial_map σ.N' A}
    {P : CompatibleCoordinateModel σ A} (st : WeightedCoordinateComparison ℂ u u' θ ϑ ν G G' P) {W : (A →ₐ[ℂ] ℂ) → ℝ} {f : (Fin ρ × Fin j → Fin p) → A} {g : A} (li : CoordinateDerivationData ϑ δ G' P W f g)
    (ι : A →ₐ[ℂ] A') (h : ∀ i x, δ' i (ι x) = ι (δ i x)) (un : IsUnit (ι g)) (symmetric_shear_conjugation : ι g ≠ 0) {τ : Fin p → A'}
    (du : ∀ i l, δ' i (τ l) = if i = l then 1 else 0) : derivation_weight_bound δ' fun φ => W (φ.comp ι) * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ := by
  obtain ⟨st', tr, -⟩ := cont_diff_at_smul_fderiv_apply ℂ ℂ A A' J J' σ p u u' θ ϑ ν (ι : A →+* A') δ δ' G G' P (fun φ => φ.comp ι) (fun _ _ => rfl) h st
  refine lp A' J J' σ p j ρ u u' θ ϑ ν τ δ' _ _ _ (fun φ => W (φ.comp ι)) (fun I => ι (f I)) (ι g) st'
    ⟨⟨li.pos.1, symmetric_shear_conjugation, li.pos.2.2.imp fun I e => congrArg ι e⟩, fun φ v => (tr φ _ v).trans (li.last _ v), fun φ n => ?_⟩ un du
  simp only [tr]
  exact li.gram (φ.comp ι) n

theorem intermediate_valuation_of_ring_and_matrix : ReductionAndAtlasHypotheses → ValuationRingParametrization → separated_basis_arithmetic_scheme_condition → constant_of_chart_locally_constant → discriminant_error_bound → bounded_valuation_extension_condition → intermediate_valuation_compatibility_1 → subalgebra_derivation_criterion := by
  intro o real_imag_entry_realizations co lc li lp cont_diff_at_smul_fderiv_apply E _ _ p m A τ δ₀ δ y hb hr hδ σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B p0 st hB fb ⟨h₀, m1, bu⟩
  have cn := lc E p m A τ δ₀ δ y hb hr hδ (fun φ => ν (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ))) fun U Φ s =>
    st.iter.const p U _ _ _ ((co p ℂ A J J' U Φ s.1 s.2.1).2 σ G G' P st.base st.top st.patch)
  choose C C0 hC using fun h => valuation_comparison_of_linear_forms cn (fb h)
  obtain ⟨K, c, hK⟩ := exists_geometric_bound_of_generators (C0 h₀) (hC h₀) hB (top hr.gen) m1 bu
  obtain ⟨j, ρ, W, f, g, ln⟩ := li E p m A τ δ₀ δ y hb hr hδ σ J J' u u' θ ϑ ν G G' P K c st hK
  have norm_sq_mul_pow_le_sum_of_squares := fun h => weighted_norm_mul_le (C0 h) (hC h) hB o.matrix_independence ln
  obtain ⟨Δ, A', -, hr', gi⟩ := (real_imag_entry_realizations ℂ E p _ δ₀ {(g : E)⁻¹} hb (Set.finite_singleton _)).2 m _ A hr
  have le : A ≤ A' := hr.gen.trans_le (le_of_le_of_eq (by exact Algebra.adjoin_mono (Set.range_subset_iff.2 fun i => ⟨i.succ, rfl⟩)) hr'.gen.symm)
  obtain ⟨ι, hι⟩ : ∃ ι : A →ₐ[ℂ] A', ∀ x, (ι x : E) = x := ⟨Subalgebra.inclusion le, fun _ => rfl⟩
  choose δ' prime_measure_eq_3 using fun i => exists_residue_specialization A' (δ₀ i) (hr'.keep i)
  obtain ⟨-, symmetric_shear_conjugation, I₀, hI⟩ := ln.pos
  have g1 : (g : E) ≠ 0 := fun e => symmetric_shear_conjugation (Subtype.ext e)
  have un : IsUnit (ι g) := IsUnit.of_mul_eq_one ⟨_, gi rfl⟩ (Subtype.ext ((congrArg (· * (g : E)⁻¹) (hι g)).trans (mul_inv_cancel₀ g1)))
  have du : ∀ i l, δ' i (ι (τ l)) = if i = l then 1 else 0 := fun i l => Subtype.ext (by
    rw [prime_measure_eq_3, hι, hb.dual i l]
    split_ifs <;> rfl)
  have chart_linear_comp_eq_transition := localized_indicator_weight_sub_eq lp cont_diff_at_smul_fderiv_apply st ln ι (fun i x => Subtype.ext (by rw [prime_measure_eq_3, hι, hι, hδ])) un un.ne_zero du
  have := hr'.exists_valuation_extension_adjoin
  obtain ⟨k, π, h_loc_21154, hπ⟩ := exists_adjoin_coeffs_of_valuation_cover o.finite_valuation_condition_15 A' (fun i => ι (τ i)) δ' _ (fun I => ι (f I)) (fun h i c => ι (M h i c)) (fun h β => ι (a h β))
    (fun h => ι (b h)) p0 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hr'.gen.symm⟩) (by simpa only [hι] using hb.basis) du (fun i => ⟨_, prime_measure_eq_3 i⟩) chart_linear_comp_eq_transition
    (I₀ := I₀) (by rwa [hι, hI]) fun h I => (norm_sq_mul_pow_le_sum_of_squares h I).imp fun B' q φ => q (φ.comp ι) (un.map φ).ne_zero
  simp only [hι] at hπ
  refine ⟨k, π, h_loc_21154, fun O exists_invariant_of_bounded_degree h ha wed_100 i I => ?_⟩
  have e : ((tendsto_of_flat_valuation_transfer (fun i => ι (τ i)) i : A') : E) = (tendsto_of_flat_valuation_transfer τ i : A) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hι _
  rw [← e]
  exact hπ O exists_invariant_of_bounded_degree h ha wed_100 i I

end ProjectiveVarieties_1
