module
public import P.MapMemSpanRange_M19236
public import P.PolynomialSystemCoefficientBound_M90665
public import P.AlgebraicIndependentSumElim_M84620

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace theta_embedding_of_point_specialization

theorem trdeg_le_of_vanishing_implication {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set is_admissible_complex_matrix := IntermediateField.adjoin E (Set.range x)
  let x' : n → is_admissible_complex_matrix := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : is_admissible_complex_matrix, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have is_unit_of_matrix_base_change : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val is_admissible_complex_matrix) = is_admissible_complex_matrix := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val is_admissible_complex_matrix) := by
      rw [is_unit_of_matrix_base_change]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) is_admissible_complex_matrix := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, polynomial_criterion_of_level_bounds, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => polynomial_criterion_of_level_bounds a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val is_admissible_complex_matrix) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set h_loc_8540 := IntermediateField.adjoin E (Set.range ξ)
  let coordinate_values : n → h_loc_8540 := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have h_mem_1175 : AlgebraicIndependent E (coordinate_values ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := intermediate_field_condition_108.aeval_alg_hom_apply h_loc_8540.val (coordinate_values ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact h_mem_1175.cardinalMk_le_trdeg

theorem tensor_product_independence {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (compatible_differential_systems : Derivation E K K)
    (lie_word_valuation_family : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (compatible_differential_systems a)) ∧ ∀ c, D (j c) = j (lie_word_valuation_family c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_of_algebraic_independent (C := M) (K := M)
    (algebraic_independent_sum_elim i j hi hs.1 hs'.1) (Sum.elim (fun t => i (compatible_differential_systems t)) fun t => j (lie_word_valuation_family t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have house_zero_2 : D.compAlgebraMap K - (Algebra.linearMap K M).compDer compatible_differential_systems = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (compatible_differential_systems t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) house_zero_2
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have house_zero_2 : D.compAlgebraMap L - (Algebra.linearMap L M).compDer lie_word_valuation_family = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (lie_word_valuation_family t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) house_zero_2
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : SmoothHomogeneousPresentation) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem point_derivation_coordinate_zero (δ : S.G.FieldValuedPoint L) : S.point_derivation_coordinate 0 δ = 0 := by
  obtain ⟨o, ζ, h_loc_18873, hζ⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous δ
  funext a
  rw [SmoothHomogeneousPresentation.point_derivation_coordinate, S.G.sum_assignment_terms S.homogeneous a _ hζ h_loc_18873]
  simp [HomogeneousCoefficientSystem.value_1]

end theta_embedding_of_point_specialization

theorem number_field_valuation_condition_valid : theta_embedding_of_point_specialization := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen nonvanishing_on_closed_ball_of_frequently h_loc_24045 h_lt_96 D'
  classical
  obtain ⟨o, ξ, hξ, hP, h_loc_18392⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K L
  let WP := intermediate_field_condition_108.derivation_coordinate_map (E := S.E) S.ω o ξ
  have h_loc_18950 : ∀ D, S.point_derivation_coordinate D P = WP D := fun D => funext fun a =>
    S.G.sum_assignment_terms S.homogeneous a (D.restrictScalars S.k) hP hξ
  have h_inj_58 : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, h_loc_18392 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, h_loc_19121, commuting_matrix_polynomial_relation⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range WP)
  choose LieDirectSumDecomposition hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := K) h_loc_18392
  obtain ⟨bas, -⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine fiber_difference_membership.card_le_of_independent_in_span
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr h_inj_58)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [commuting_matrix_polynomial_relation _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := theta_embedding_of_point_specialization.realises_sum_of_mapped_points S P δ nonvanishing_on_closed_ball_of_frequently i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, h_arg_9808, hQx, h_arg_9275, hxc, hspec⟩ := hPQ.exists_siegel_combination_matrix S.homogeneous
  have h_loc_6618 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := theta_embedding_of_point_specialization.trdeg_le_of_vanishing_implication ξ₁ x hspec
    rwa [SmoothHomogeneousPresentation.projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders S hgen h_arg_9808 h_arg_9275.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let modular_invariant_identity : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range modular_invariant_identity) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨h_loc_20774, analytic_relation_fraction, definable_irreducible_chart_criterion⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := F) hxF
  obtain ⟨exists_finite_lie_basis, h_arg_12676⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (C := F) (K := F) definable_irreducible_chart_criterion
  have h_loc_12245 : h_loc_20774 ≤ n := by
    have h1 := definable_irreducible_chart_criterion.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le h_loc_6618
  obtain ⟨w, hw⟩ : ∃ w : Fin h_loc_20774 → Fin S.ω.g → M, w = fun u a => F.val (S.ω.value_1 a b modular_invariant_identity (exists_finite_lie_basis u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.point_derivation_coordinate D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.point_derivation_coordinate D Q = fun a => S.ω.value_1 a b (fun l => F.val (modular_invariant_identity l)) D :=
      funext fun a => S.G.sum_assignment_terms S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact fiber_difference_membership.homogeneous_coefficients_base_change S.ω b modular_invariant_identity definable_irreducible_chart_criterion (fun u => exists_finite_lie_basis u) h_arg_12676 F.val D
  have h_loc_24911 : ∀ (compatible_differential_systems : Derivation S.E K K) (lie_word_valuation_family : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (compatible_differential_systems a)) → (∀ c, D (j c) = j (lie_word_valuation_family c)) →
      S.point_derivation_coordinate D Q = fun a => i (S.point_derivation_coordinate compatible_differential_systems P a) + j (S.point_derivation_coordinate lie_word_valuation_family δ a) := by
    intro compatible_differential_systems lie_word_valuation_family D h_loc_20039 h_le_2821
    rw [← hQ]
    funext a
    simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, map_add]
    rw [S.G.base_change_of_compatible_maps S.homogeneous (i.restrictScalars S.k) a (compatible_differential_systems.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => h_loc_20039 t) P, S.G.base_change_of_compatible_maps S.homogeneous (j.restrictScalars S.k) a (lie_word_valuation_family.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => h_le_2821 t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, h_loc_20039, h_le_2821⟩ := theta_embedding_of_point_specialization.tensor_product_independence i j hi (LieDirectSumDecomposition s) 0
    have h1 := h_loc_24911 (LieDirectSumDecomposition s) 0 D h_loc_20039 h_le_2821
    rw [theta_embedding_of_point_specialization.point_derivation_coordinate_zero S, h_loc_18950, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.point_derivation_coordinate D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    fiber_difference_membership.linear_independent_of_identity_minor (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [h_loc_19121]
      split_ifs <;> simp
  obtain ⟨D, h_loc_20039, h_le_2821⟩ := theta_embedding_of_point_specialization.tensor_product_independence i j hi 0 D'
  have hxV := hV D
  rw [h_loc_24911 0 D' D h_loc_20039 h_le_2821, theta_embedding_of_point_specialization.point_derivation_coordinate_zero S] at hxV
  generalize wed_100 : S.point_derivation_coordinate D' δ = v at hxV ⊢
  have h_mem_206 : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := fiber_difference_membership.card_le_of_independent_in_span hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using h_mem_206
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [h_loc_19121, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [h_loc_19121, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have h_loc_9216 : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let add_le_of_power_bounds := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (add_le_of_power_bounds u : L)
  have hl : LinearIndependent S.E l := add_le_of_power_bounds.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => add_le_of_power_bounds.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have h_loc_15804 : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (add_le_of_power_bounds.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have h_loc_16179 : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [h_loc_15804 a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [h_loc_15804 (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have spe_100 := h_loc_9216 a
    rw [e1] at spe_100
    simp only [e2] at spe_100
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at spe_100
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← spe_100]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := theta_embedding_of_point_specialization.coeff_eq_zero_of_tensor_independent i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.point_derivation_coordinate D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • LieDirectSumDecomposition s, ?_⟩
    rw [h_loc_18950, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_loc_16179 a u]
    simp [Algebra.smul_def]
  have h_le_6593 : ∀ u, ∑ a, h_loc_24045 a * d a u = 0 := fun u => h_lt_96 (fun a => d a u) (hN u)
  calc ∑ a, h_loc_24045 a • v a = ∑ a, h_loc_24045 a • ∑ u, d a u • l u := by simp only [← h_loc_15804]
    _ = ∑ u, (∑ a, h_loc_24045 a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [h_le_6593]

end Corollaries_1.LogCotangent_1
