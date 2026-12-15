import P.ExistsBoundedIndexSpanningFamily_M97773

noncomputable section

open scoped Classical

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Finset IntegerFinset

theorem matrix_independence_condition_holds_1 : corrected_weight_of_matrix_independence := by
  intro local_measure_eq h_loc_12207 hSp k A B ι _ _ _ Y n Non_101 Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763, h_le_1065⟩ := hSp k A B ι Y n Non_101 Γ π D e r q hG
  obtain ⟨m, hm1, par_101⟩ := hτ
  beta_reduce at hm1 par_101
  obtain ⟨padic_field_derivation, is_compatible_lie_extension, analytic_polynomial_condition_of_special_linear⟩ := hT.indicator_transform_at_six
  have hoff : ∀ β ∈ Non_101, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have uniform_intermediate_valuation_condition_1 : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ Non_101, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have h_loc_19803 : ∀ β, β ∉ D.image π → β ∉ Non_101 → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have h_mem_44 : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    degree_bound_of_polynomial_identity h_loc_12207 hT hf (uniform_intermediate_valuation_condition_1 x hx) (by omega)
  have ind_103 : ∀ β ∈ Non_101, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    valuation_exponent_eq_of_agree h_loc_12207 hT hf (hnd β hβ) (by ring) (by omega)
  have hne_106 : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ Non_101
    · exact degree_bound_of_polynomial_identity h_loc_12207 hT hf (hnd β hβ) (by omega)
    · exact valuation_exponent_eq_of_agree h_loc_12207 hT hf (h_loc_19803 β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ Non_101 ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (Non_101 ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ Non_101, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have h_mem_1503 : ∀ g, (∀ y ∈ (Y.cont_diff_and_polynomial_of_linear_generators g).support, y ∈ S) →
      s (Y.cont_diff_and_polynomial_of_linear_generators g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (polynomial_family_relation_of_det_bound j) g • e x j := fun g hg => by
    have h1 : Y.cont_diff_and_polynomial_of_linear_generators g = ∑ y ∈ S, Finsupp.single y (Y.cont_diff_and_polynomial_of_linear_generators g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.cont_diff_and_polynomial_of_linear_generators g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ Non_101, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.cont_diff_and_polynomial_of_linear_generators g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, h_le_1065 β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, h_le_7763 x hx j, Y.coordinate_apply_eq_c]
  have h_mem_1642 : ∀ f, (∀ β ∉ Non_101, Y.G β 0 f) → (∀ β ∈ Non_101, Y.G β (-n) f) →
      ∀ y ∈ (Y.cont_diff_and_polynomial_of_linear_generators (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.coordinate_apply_eq_c] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (h_mem_44 x hx f (h0 _ (hG.off x hx)) (polynomial_family_relation_of_det_bound i) (by unfold polynomial_family_relation_of_det_bound; omega))
    · by_cases hβ : β ∈ Non_101
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (ind_103 β hβ f (hn β hβ) (polynomial_family_relation_of_det_bound i) (by unfold polynomial_family_relation_of_det_bound; omega))
      · exact absurd (hne_106 β hb f (h0 β hβ) (polynomial_family_relation_of_det_bound i) (by unfold polynomial_family_relation_of_det_bound; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ Non_101, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have number_field_polynomial_4 := (local_measure_eq k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.cont_diff_and_polynomial_of_linear_generators) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.cont_diff_and_polynomial_of_linear_generators (T (q i))) = _
      rw [h_mem_1503 _ (h_mem_1642 _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.eval_sum_elim_eq_algebra_map_mul T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k) := by
    intro β j
    simp only [DerivationEmbeddingInvariance.eval_sum_elim_eq_algebra_map_mul, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, DerivationEmbeddingInvariance.coordinate_apply_eq_c,
      ↓reduceIte]
    change Y.m T β (polynomial_family_relation_of_det_bound j) (polynomial_family_relation_of_det_bound j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (local_measure_eq k A A).2.2.2.2.2 (B × ℕ) S (Y.cont_diff_and_polynomial_of_linear_generators ∘ₗ T ∘ₗ s - Y.eval_sum_elim_eq_algebra_map_mul T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (polynomial_family_relation_of_det_bound i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have nonnegative_scale_3 : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact h_mem_44 x hx f' hf' (polynomial_family_relation_of_det_bound i) (by unfold polynomial_family_relation_of_det_bound; omega)
      · exact hne_106 β hb f' hf' (polynomial_family_relation_of_det_bound i) (by unfold polynomial_family_relation_of_det_bound; omega)
    have h1 := ((h_loc_12207 k A B Y).2.2 T padic_field_derivation is_compatible_lie_extension analytic_polynomial_condition_of_special_linear).2.2.2 (s v) β i hloc
    change Y.cont_diff_and_polynomial_of_linear_generators (T (s v)) (β, i) - Y.eval_sum_elim_eq_algebra_map_mul T v (β, i) = 0
    rw [h1, show Y.eval_sum_elim_eq_algebra_map_mul T (Y.cont_diff_and_polynomial_of_linear_generators (s v)) (β, i) - Y.eval_sum_elim_eq_algebra_map_mul T v (β, i) = -Y.eval_sum_elim_eq_algebra_map_mul T (v - Y.cont_diff_and_polynomial_of_linear_generators (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, DerivationEmbeddingInvariance.eval_sum_elim_eq_algebra_map_mul, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := det_eq_weight_two_minor v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.coordinate_apply_eq_c, smul_eq_mul]
      refine mul_eq_zero_of_right _ (transformed_coeff_eq_zero h_loc_12207 hT (coordinate_mem_span β (polynomial_family_relation_of_det_bound j)) fun l hl => ?_)
      rcases lt_or_ge (polynomial_family_relation_of_det_bound i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : polynomial_family_relation_of_det_bound i - l + 1 = 1 := by unfold polynomial_family_relation_of_det_bound at *; omega
        have e2 : l + n * 1 = 0 := by unfold   polynomial_family_relation_of_det_bound at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have h_loc_15202 : endomorphism_trace (Y.cont_diff_and_polynomial_of_linear_generators ∘ₗ T ∘ₗ s - Y.eval_sum_elim_eq_algebra_map_mul T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (polynomial_family_relation_of_det_bound j) (T (e x j)) - α (π x) 1 * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) +
        ∑ β ∈ Non_101, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.cont_diff_and_polynomial_of_linear_generators (T (s _)) _ - Y.eval_sum_elim_eq_algebra_map_mul T _ _ = _
      rw [h_le_7763 x hx j, Y.coordinate_apply_eq_c, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.cont_diff_and_polynomial_of_linear_generators (T (s _)) _ - Y.eval_sum_elim_eq_algebra_map_mul T _ _ = _
      rw [h_le_1065 β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.cont_diff_and_polynomial_of_linear_generators) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((local_measure_eq k A A).2.2.2.2.2 (B × ℕ) (Non_101 ×ˢ range n.toNat)
    (LinearMap.id - Y.cont_diff_and_polynomial_of_linear_generators ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := det_eq_weight_two_minor v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (endomorphism_trace ((LinearMap.id - s ∘ₗ Y.cont_diff_and_polynomial_of_linear_generators) ∘ₗ T) + endomorphism_trace (Y.cont_diff_and_polynomial_of_linear_generators ∘ₗ T ∘ₗ s - Y.eval_sum_elim_eq_algebra_map_mul T)) = _
    rw [number_field_polynomial_4.2, h_loc_15202, par_101]
    have h3 : ∑ β ∈ Non_101, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) =
        -((∑ β ∈ Non_101, α β 1) * ∑ j ∈ range (n - 1).toNat, ((polynomial_family_relation_of_det_bound j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ Non_101, α β 1) * exi_200 (k := k) hG.pos

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
