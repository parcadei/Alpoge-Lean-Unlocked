import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.SumSmulDerivationApply_M58578
import R.IterateIdealSucc_M70167
import R.LeIdealTransform_M25312

namespace SchemeGeometry_7
namespace PolynomialGeometry

private theorem finite_derivation_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {μ : Type*} (u : Finset μ) (D : μ → Derivation R A A) (x : A) :
    (∑ j ∈ u, D j) x = ∑ j ∈ u, (D j) x := by
  classical
  refine Finset.induction_on u ?_ ?_
  · simp
  · intro b t hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    simp

private theorem smul_derivation_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (a : A) (D : Derivation R A A) (x : A) : (a • D) x = a * D x := by
  simp

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem coordinate_map_regular_element
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_2404 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (L L' : Ideal S₁) (c : ℕ)
    (blo_104 : Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1)} * L = Ideal.map φ J)
    (hD : Ideal.map φ (relative_ideal_transform_1 k J) ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ c} * L')
    (g : S₁) (hg : g ∈ L) :
    coordinate_derivation_2 k ι S₁ i g ∈ L ⊔ L' := by
  have h_loc_21740 : Ideal.span (⇑φ '' (J : Set S)) = Ideal.map φ J := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hgen : ∀ x ∈ (⇑φ '' (J : Set S)),
      coordinate_derivation_2 k ι S₁ i x ∈ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : coordinate_derivation_2 k ι S₁ i (φ f)
        = exists_geometric_bound_of_generators k ι S₁ s * φ (coordinate_derivation_2 k ι S i f) :=
      chart_coordinate_of_ne_pivot k ι S S₁ φ T s combine_arithmetic_bounds hs hout i h_mem_2404 his f
    have h2 : φ (coordinate_derivation_2 k ι S i f) ∈ Ideal.map φ (relative_ideal_transform_1 k J) :=
      Ideal.mem_map_of_mem φ
        (derivation_mem_differential_ideal_1 k J (coordinate_derivation_2 k ι S i) (SetLike.mem_coe.mp hf))
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.mp (hD h2)
    rw [h1, ← hzeq]
    exact Ideal.mem_span_singleton_mul.mpr ⟨z, Submodule.mem_sup_right hz, by ring⟩
  have h_loc_5913 : Ideal.span (⇑φ '' (J : Set S))
      ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rw [h_loc_21740, ← blo_104]
    exact Ideal.mul_mono_right le_sup_left
  have hmem : exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1) * g ∈ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [h_loc_21740, ← blo_104]
    exact Ideal.mem_span_singleton_mul.mpr ⟨g, hg, rfl⟩
  have key := derivation_mem_of_span_1 (coordinate_derivation_2 k ι S₁ i) h_loc_5913 hgen hmem
  have hlo_117 : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s) = 0 :=
    coordinate_eval_ne k ι S₁ i s his
  have h_loc_3144 : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hlo_117, smul_zero, smul_zero]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : coordinate_derivation_2 k ι S₁ i (exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1) * g)
      = exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1) * coordinate_derivation_2 k ι S₁ i g := by
    rw [Derivation.leibniz, h_loc_3144, smul_zero, add_zero, smul_eq_mul]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at key
  obtain ⟨w, hw, h_loc_23565⟩ := Ideal.mem_span_singleton_mul.mp key
  have hnz : exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1) ∈ nonZeroDivisors S₁ := pow_mem hnzd (c + 1)
  have h0 : (coordinate_derivation_2 k ι S₁ i g - w) * exists_geometric_bound_of_generators k ι S₁ s ^ (c + 1) = 0 := by
    linear_combination -h_loc_23565
  have h1 : coordinate_derivation_2 k ι S₁ i g - w = 0 :=
    (mem_nonZeroDivisors_iff.mp hnz).2 _ h0
  have h2 : coordinate_derivation_2 k ι S₁ i g = w := by
    have h3 := congrArg (fun t => t + w) h1
    simpa using h3
  rw [h2]
  exact hw

theorem coordinate_map_on_center [Fintype ι]
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_2404 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (blo_104 : Ideal.map φ J ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S i}) J)
      ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - 1)}
          * ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h_iff_56 : ∀ f ∈ J, ∃ f₁ ∈ J₁, φ f = exists_geometric_bound_of_generators k ι S₁ s ^ (e + 1) * f₁ := by
    intro f hf
    obtain ⟨f₁, hf₁, hfe⟩ := Ideal.mem_span_singleton_mul.mp (blo_104 (Ideal.mem_map_of_mem φ hf))
    exact ⟨f₁, hf₁, hfe.symm⟩
  have htan : ∀ j : ι, j ≠ i →
      coordinate_derivation_2 k ι S₁ j ∈ tangent_derivations k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) := by
    intro j hj
    rw [derivation_preserves_principal_ideal_iff]
    rw [coordinate_eval_ne k ι S₁ j i hj]
    exact Submodule.zero_mem _
  have h_loc_14168 : (exists_geometric_bound_of_generators k ι S₁ i) • coordinate_derivation_2 k ι S₁ i
      ∈ tangent_derivations k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) :=
    smul_mem_log_derivations k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i})
      (Ideal.subset_span (Set.mem_singleton _)) (coordinate_derivation_2 k ι S₁ i)
  rw [Ideal.map_le_iff_le_comap, ideal_transform_le_iff]
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := h_iff_56 f hf
    refine Ideal.mem_span_singleton_mul.mpr ⟨exists_geometric_bound_of_generators k ι S₁ s * f₁, ?_, ?_⟩
    · exact le_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ (J₁.mul_mem_left _ hf₁)
    · rw [hfe]; ring
  · intro D hD f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := h_iff_56 f hf
    have hpd : ∀ j : ι, j ≠ i →
        coordinate_derivation_2 k ι S₁ j f₁ ∈ ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ := by
      intro j hj
      exact derivation_mem_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁
        (coordinate_derivation_2 k ι S₁ j) (htan j hj) hf₁
    have h_loc_16095 : exists_geometric_bound_of_generators k ι S₁ i * coordinate_derivation_2 k ι S₁ i f₁
        ∈ ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ := by
      have h := derivation_mem_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁
        ((exists_geometric_bound_of_generators k ι S₁ i) • coordinate_derivation_2 k ι S₁ i) h_loc_14168 hf₁
      rwa [smul_derivation_apply] at h
    have h_loc_20039 : D (exists_geometric_bound_of_generators k ι S i) ∈ Ideal.span {exists_geometric_bound_of_generators k ι S i} :=
      (derivation_preserves_principal_ideal_iff k (exists_geometric_bound_of_generators k ι S i) D).mp hD
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h_loc_20039
    have hDf : φ (D f) = ∑ j : ι, φ (D (exists_geometric_bound_of_generators k ι S j)) * φ (coordinate_derivation_2 k ι S j f) := by
      have h0 : D f = ∑ j : ι, D (exists_geometric_bound_of_generators k ι S j) * coordinate_derivation_2 k ι S j f := by
        conv_lhs => rw [derivation_eq_sum_coordinate_derivations k ι S D]
        rw [finite_derivation_apply]
        exact Finset.sum_congr rfl (fun j _ => smul_derivation_apply _ _ _)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_mul φ _ _)
    rw [hDf]
    refine Ideal.sum_mem _ ?_
    intro j _
    by_cases hji : j = i
    · rw [hji]
      have h1 : φ (coordinate_derivation_2 k ι S i f)
          = exists_geometric_bound_of_generators k ι S₁ s ^ e * coordinate_derivation_2 k ι S₁ i f₁ :=
        coordinate_map_of_regular_generator k ι S S₁ φ T s combine_arithmetic_bounds hs hout hnzd i h_mem_2404 his f f₁ e hfe
      have h2 : φ (D (exists_geometric_bound_of_generators k ι S i)) = φ a * (exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s) := by
        rw [← ha, map_mul, combine_arithmetic_bounds i h_mem_2404 his]
      rw [h1, h2]
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨φ a * exists_geometric_bound_of_generators k ι S₁ s * (exists_geometric_bound_of_generators k ι S₁ i * coordinate_derivation_2 k ι S₁ i f₁),
          Ideal.mul_mem_left _ _ h_loc_16095, by ring⟩
    · have hlo_102 : φ (coordinate_derivation_2 k ι S j f)
          ∈ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ e}
              * ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ := by
        by_cases h_loc_10535 : j ∈ T
        · by_cases hjs : j = s
          · rw [hjs]
            have h1 := chart_product_of_regular_pivot k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 hnzd f f₁ e hfe
            have h_loc_19016 : exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ s f₁ + ((e + 1 : ℕ) : S₁) * f₁
                - ∑ l ∈ T.erase s, exists_geometric_bound_of_generators k ι S₁ l * coordinate_derivation_2 k ι S₁ l f₁
                ∈ ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ := by
              refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
              · exact Ideal.mul_mem_left _ _ (hpd s his.symm)
              · exact Ideal.mul_mem_left _ _
                  (le_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) J₁ hf₁)
              · refine Ideal.sum_mem _ ?_
                intro l _
                by_cases hli : l = i
                · rw [hli]; exact h_loc_16095
                · exact Ideal.mul_mem_left _ _ (hpd l hli)
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, h_loc_19016, rfl⟩
          · have h1 :=
              coordinate_map_of_regular_generator k ι S S₁ φ T s combine_arithmetic_bounds hs hout hnzd j h_loc_10535 hjs f f₁ e hfe
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpd j hji, rfl⟩
        · have h1 :=
            chart_coordinate_of_mem k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 j h_loc_10535 f f₁ e hfe
          rw [h1]
          exact Ideal.mem_span_singleton_mul.mpr
            ⟨exists_geometric_bound_of_generators k ι S₁ s * coordinate_derivation_2 k ι S₁ j f₁,
              Ideal.mul_mem_left _ _ (hpd j hji), by ring⟩
      exact Ideal.mul_mem_left _ _ hlo_102

theorem coordinate_map_on_distinguished_indices [Fintype ι]
    (combine_arithmetic_bounds : ∀ i ∈ T, i ≠ s → φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i * exists_geometric_bound_of_generators k ι S₁ s)
    (hs : φ (exists_geometric_bound_of_generators k ι S s) = exists_geometric_bound_of_generators k ι S₁ s)
    (hout : ∀ i ∉ T, φ (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι S₁ i)
    (h_loc_23778 : s ∈ T) (hnzd : exists_geometric_bound_of_generators k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_2404 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (blo_104 : Ideal.map φ J ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (iterate_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S i}) j J)
      ≤ Ideal.span {exists_geometric_bound_of_generators k ι S₁ s ^ (m - j)}
          * iterate_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) j J₁ := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [iterate_transform_zero, iterate_transform_zero, Nat.sub_zero]
      exact blo_104
  | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := coordinate_map_on_center k ι S S₁ φ T s combine_arithmetic_bounds hs hout h_loc_23778 hnzd i h_mem_2404 his
        (iterate_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S i}) j J)
        (iterate_ideal_transform k (Ideal.span {exists_geometric_bound_of_generators k ι S₁ i}) j J₁) (m - j) (by omega) h1
      rw [iterate_ideal_transform_succ, iterate_ideal_transform_succ]
      have hsub : m - j - 1 = m - (j + 1) := by omega
      rwa [hsub] at h2

end PolynomialGeometry
end SchemeGeometry_7
