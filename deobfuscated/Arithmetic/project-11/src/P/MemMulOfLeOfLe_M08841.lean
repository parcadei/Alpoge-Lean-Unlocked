import P.TransformVariable_M98116
import P.RemainingSizeBounds_M02868

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Helpers

variable {p : ℕ}

private theorem weight_filtration_estimate_1 [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {rr : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n}
    {j : ℕ} {x : Pol_101 K fun _ : ι => n} (h1 : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w_arith.associated_submodule_2 p K n k rr ⊔
      w_arith.null p K n k rr τ γ U j) * weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rr τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

private theorem mem_mul_of_le_of_le {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M M' N N' : Submodule R A} (hM : M ≤ M') (hN : N ≤ N') {x : A} (hx : x ∈ M * N) :
    x ∈ M' * N' :=
  mul_le_mul' hM hN hx

private theorem box_slice_map_bound [Fact p.Prime] {d r m : ℕ} (i : Fin d)
    {M : Submodule (padic_matrix_set_transform p) (Pol_101 (padic_matrix_set_transform p) (presentation_bound r m))}
    {M' : Submodule (padic_matrix_set_transform p) (Pol_101 (padic_matrix_set_transform p) (presentation_multiindex d r m))}
    (hM : M.map (box_slices p _ d r m i).toLinearMap ≤ M') {a : ℝ} {x : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)}
    (hx : x ∈ M * weight_filtration_1 p (presentation_bound r m) _ 1 a) :
    box_slices p _ d r m i x ∈ M' * weight_filtration_1 p (presentation_multiindex d r m) _ 1 a := by
  have hN : (weight_filtration_1 p (presentation_bound r m) (padic_matrix_set_transform p) 1 a).map (box_slices p _ d r m i).toLinearMap ≤
      weight_filtration_1 p (presentation_multiindex d r m) _ 1 a :=
    Submodule.map_le_iff_le_comap.2 fun Q hQ => box_slices_mem_filtration p d r m i 1 a Q hQ
  have hx' := Submodule.mem_map_of_mem (f := (box_slices p _ d r m i).toLinearMap) hx
  rw [Submodule.map_mul] at hx'
  exact mem_mul_of_le_of_le hM hN hx'

private theorem weight_filtration_sup_bound [Fact p.Prime] (d r m k : ℕ) (i : Fin d)
    (S : Set (Pol_101 (padic_matrix_set_transform p) (presentation_bound r m))) (a b : ℝ) {x : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)}
    (hx : x ∈ Submodule.span _ S * weight_filtration_1 p (presentation_bound r m) _ 1 a ⊔
      bounded_presentation_submodule p (padic_matrix_set_transform p) r m k * weight_filtration_1 p (presentation_bound r m) _ 1 b) :
    box_slices p _ d r m i x ∈
      Submodule.span _ ((box_slices p _ d r m i).toLinearMap '' S) *
          weight_filtration_1 p (presentation_multiindex d r m) _ 1 a ⊔
        multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k * weight_filtration_1 p (presentation_multiindex d r m) _ 1 b := by
  obtain ⟨u, hu, v, wed_100, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (box_slice_map_bound i (Submodule.map_span _ _).le hu))
    (Submodule.mem_sup_right
      (box_slice_map_bound i (map_box_slice_le p d r m k i) wed_100))

private theorem map_box_slices_le_span [Fact p.Prime] (d r m k G : ℕ) (i : Fin d) :
    (Submodule.span (padic_matrix_set_transform p) {idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map ^ G} ⊔
        bounded_presentation_submodule p (padic_matrix_set_transform p) r m k).map (box_slices p _ d r m i).toLinearMap ≤
      Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ G} ⊔
        multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (map_box_slice_le p d r m k i)
  rw [AlgHom.toLinearMap_apply, map_pow, idempotent_presentation_polynomial, average_norm_rename, rename_X]

private theorem presentation_weight_filtration_bound [Fact p.Prime] {d r s l m κ k : ℕ} (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ)
    (hk : d * (auxiliary_degree_bound_1 r s l m + w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → Pol_101 (padic_matrix_set_transform p) (presentation_multiindex d r m))
    (hg : ∀ i, g i ∈ weight_filtration_1 p (presentation_multiindex d r m) _ 1 (auxiliary_degree_bound_1 r s l m) ∧
      g i ∈ weight_filtration_1 p (presentation_multiindex d r m) _ (fun x => τ x.1) (presentation_weight_bound_1 r s l m τ) ∧
      g i ∈ (Submodule.span _
          {disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) (padic_matrix_set_transform p) (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ (w_arith.translated_modular_norm.cross_ratios_in_subfield
              m * (l - (2 * s + 1)))} ⊔
        multiindex_presentation_submodule p _ d r m k) *
          weight_filtration_1 p (presentation_multiindex d r m) _ 1 (auxiliary_degree_bound_1 r s l m)) :
    ∏ i, g i ∈ w_arith.translated_modular_norm.bounded_polynomial_subspace_1 p (padic_matrix_set_transform p) d r m k τ (w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ) (w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span d s l m κ)
        1 := by
  classical
  set G := w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1))
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxiliary_degree_bound_1 r s l m := Nat.cast_nonneg _
  have h_loc_23798 : (d : ℝ) * (auxiliary_degree_bound_1 r s l m + G) ≤ k := by exact_mod_cast hk
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) (padic_matrix_set_transform p) (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ G} ≤
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 G := fun i => by
    have hX : disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) (padic_matrix_set_transform p) (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map, i)) ∈
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 1 := by
      simpa using average_mem_weight_filtration (p := p) (fun _ => Nat.le_add_left 1 m)
        (isHomogeneous_X (padic_matrix_set_transform p) (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map, i))
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using pow_mem_weight_filtration_4 hX G)
  have hy : ∀ i, g i ∈ Submodule.span (padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) (padic_matrix_set_transform p) (X (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map, i)) ^ G} *
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 (auxiliary_degree_bound_1 r s l m) ⊔
      multiindex_presentation_submodule p _ d r m k *
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 (auxiliary_degree_bound_1 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (uniform_bound_of_component_bounds (multiindex_presentation_submodule p _ d r m k) _ g
    (β := G + auxiliary_degree_bound_1 r s l m) le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1)
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  refine weight_filtration_estimate_1 (rr := presentation_polynomial_lift p _ d r m) (j := 0) ?_ ?_ fun _ => ?_
  · refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg has_matrix_derivative_at_ratio hG]
  · refine mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w_arith.translated_modular_norm.recursive_weight_bound,
      presentation_weight_bound_1]
    push_cast; ring
  · obtain ⟨u, hu, v, wed_100, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul_of_le_of_le ?_ (mem_weight_filtration_mono_2 (by nlinarith [mul_nonneg has_matrix_derivative_at_ratio hG])) hu)
      (mem_mul_of_le_of_le (le_sup_right.trans le_sup_left) (mem_weight_filtration_mono_2 (by linarith)) wed_100)
    rw [Submodule.prod_span_singleton, Finset.prod_pow]
    exact le_sup_left.trans le_sup_left

end Helpers

theorem binary_form_filtration_bound (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (h_loc_16015 : disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) h ∈ perturbed_joint_filtration p (padic_matrix_set_transform p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (τ : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) (hτ : ∀ x, 0 ≤ τ x) :
    disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ 0) ∈
      (w_arith.translated_modular_norm.bounded_polynomial_subspace_1 p (padic_matrix_set_transform p) d r m k τ (w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ) (w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span d s l m κ) 1 ⊔
          multiindex_presentation_submodule p (padic_matrix_set_transform p) d r m k) *
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 ((w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ / 2 : ℕ) : ℝ) := by
  obtain ⟨rea_104, -, h_loc_24641⟩ := remaining_size_bounds s l m κ d r hd hr
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  set y := disjoint_average_norm_dist_bounds p (presentation_bound r m) _
    (aeval (![X w_arith.translated_modular_norm.IntegralLieBracketBasis.a, X w_arith.translated_modular_norm.IntegralLieBracketBasis.c - X w_arith.translated_modular_norm.IntegralLieBracketBasis.a] : Fin 2 → MvPolynomial
        (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (padic_matrix_set_transform p)) h)
  have bounded_field_representation_one := binary_form_weighted_slice_estimate p r s l m k hr hl (by omega) (by omega) τ hτ h δ htd
    h_loc_16015
  have h_mem_1663 : disjoint_average_norm_dist_bounds p (presentation_multiindex d r m) _ (auxiliary_coefficient_polynomial_1 (padic_matrix_set_transform p) d r h κ δ 0) =
      ∏ i, box_slices p _ d r m i y := by
    simp [auxiliary_coefficient_polynomial_1, y, average_norm_rename, translated_polynomial_eq_rename]
  rw [h_mem_1663]
  have hg0 : (0 : ℝ) ≤ elimination_degree_bound_by_parameters r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ auxiliary_degree_bound_1 r s l m := Nat.cast_nonneg _
  have h_loc_5041 : (0 : ℝ) ≤ r * δ := by positivity
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i,
      Submodule.span (padic_matrix_set_transform p) ((box_slices p _ d r m i).toLinearMap '' bounded_presentation_atlas p r s l m k τ) ≤
        weight_filtration_1 p (presentation_multiindex d r m) _ 1 (auxiliary_degree_bound_1 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact box_slices_mem_filtration p d r m i 1 _ Q hQ.2.1)
  have hP := (uniform_bound_of_component_bounds (multiindex_presentation_submodule p _ d r m k)
    (fun i => Submodule.span _ ((box_slices p _ d r m i).toLinearMap '' bounded_presentation_atlas p r s l m k τ))
    (fun i => box_slices p _ d r m i y)
    (β := auxiliary_degree_bound_1 r s l m + (2 * elimination_degree_bound_by_parameters r s l m + ((r : ℝ) + 1) * δ)) le_rfl
    (by nlinarith) (by nlinarith) hA (fun i => weight_filtration_sup_bound d r m k i _ _ _ bounded_field_representation_one)
    (fun i => box_slices_mem_filtration p d r m i 1 _ _ (translated_norm_degree_bound p _ r m h δ htd))
    Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (auxiliary_error_le_half d r s l m κ δ hd hr hδ)
  push_cast at hb
  have projective_residue_value_3 : ∏ i, Submodule.span (padic_matrix_set_transform p)
      ((box_slices p _ d r m i).toLinearMap '' bounded_presentation_atlas p r s l m k τ) ≤
        w_arith.translated_modular_norm.bounded_polynomial_subspace_1 p (padic_matrix_set_transform p) d r m k τ (w_arith.translated_modular_norm.recursive_weight_bound d r s l m κ τ) (w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span d s l m κ) 1 :=
            by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
    refine presentation_weight_filtration_bound τ ((auxiliary_exponent_le d r s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, h_loc_21465⟩ := hg (Finset.mem_univ i)
    rw [← h_loc_21465]
    exact ⟨box_slices_mem_filtration p d r m i 1 _ Q hQ.2.1, box_slices_mem_filtration p d r m i τ _ Q hQ.2.2,
      box_slice_map_bound i (map_box_slices_le_span d r m k _ i) hQ.1⟩
  obtain ⟨u, hu, v, wed_100, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_mul_of_le_of_le (projective_residue_value_3.trans le_sup_left) (mem_weight_filtration_mono_2 ?_) hu)
    (mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 ?_) wed_100)
  · nlinarith [mul_nonneg has_matrix_derivative_at_ratio hK0]
  · nlinarith

end ExplicitBounds_1.PolynomialDegree_4
