import P.AnalyticLocalSection_M94713
import P.ExistsNonzeroMinorAndLargerVanish_M12139

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ProjectiveVarieties_1
namespace binary_lie_comparison_property
variable {N : ℕ} {A J : Type} [CommRing A] {G : J → is_polynomial_map N A}
theorem pow_mul_mem_of_span_mul_le (j : J) : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
section
variable {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k}
theorem affine_ratio_cover_compatibility : power_series_evaluation_condition (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := ⟨fun h => ⟨h.1, fun j => h.2 _ (pow_mul_mem_of_span_mul_le j)⟩, fun h => ⟨h.1, fun _ hf =>
  (Ideal.span_le.2 (Set.range_subset_iff.2 h.2) : gen G ≤ RingHom.ker (eval₂Hom φ x)) hf⟩⟩
theorem tangent_iff_bounded_degree_tests (o : power_series_evaluation_condition (gen G) φ x) (w : Fin N → k) : w ∈ tangent_1 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun h j => h _ (pow_mul_mem_of_span_mul_le j), fun h f hf => Submodule.span_induction (p := fun f _ => ∑ i, eval₂ φ x (pderiv i f) * w i = 0) ?_ (by simp) ?_ ?_ hf⟩
  · rintro _ ⟨j, rfl⟩
    exact h j
  · intro f g _ _ a b
    simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  · intro c f m a
    simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, o.2 f m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, a, mul_zero]
theorem eval_jacobian_minor_1 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (row_100 G ι κ) = ((Matrix.of fun j i => eval₂ φ x (pderiv i (G j))).submatrix ι κ).det := (eval₂Hom φ x).map_det _
end
section
variable [Fintype J] {d : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (d j))
include h
theorem comp {f : is_polynomial_map N A} (hf : f ∈ gen G) (k : ℕ) :
    ∃ q : J → is_polynomial_map N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ homogeneousComponent k f = ∑ j, q j * G j := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  refine ⟨fun j => if d j ≤ k then homogeneousComponent (k - d j) (q j) else 0, fun j => ⟨?_, fun l => if_neg (not_le.2 l)⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => corrected_block_apply _ (h j) k
theorem height_bound_reindex {f : is_polynomial_map N A} (hf : f ∈ gen G) (k : ℕ) : homogeneousComponent k f ∈ gen G := by
  obtain ⟨q, -, e⟩ := comp h hf k
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (pow_mul_mem_of_span_mul_le j)
theorem homogeneous_component_mem_span {f : is_polynomial_map N A} (hf : f ∈ exists_nsmul_mem_lattice_span (gen G)) (k : ℕ) : homogeneousComponent k f ∈ exists_nsmul_mem_lattice_span (gen G) := fun l => by
  obtain ⟨e, he⟩ := hf l
  have := height_bound_reindex h he (k + e)
  rw [mul_comm, corrected_block_apply f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm] at this
  exact ⟨e, this⟩
end
variable {B : Type} [CommRing B] (ψ : A →+* B)
theorem generated_ideal_base_change : gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem map_derivation_minor {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) : row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) ι κ = map ψ (row_100 G ι κ) := by
  rw [row_100, row_100, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map)
theorem series_evaluation_base_change_iff {k : Type} [Field k] {φ : B →+* k} {x : Fin N → k} : power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) φ x ↔ power_series_evaluation_condition (gen G) (φ.comp ψ) x := by
  simp only [affine_ratio_cover_compatibility, eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map]
theorem polynomial_family_bound_map_1 {c : ℕ} (h : polynomial_map_family_bound c G) : polynomial_map_family_bound c (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) := fun k _ φ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k _ x ((series_evaluation_base_change_iff ψ).1 o)
  refine ⟨ι, κ, map ψ u, fun j => (generated_ideal_base_change (G := G ∘ ι) ψ).ge ?_, by rwa [map_derivation_minor, ← map_mul, eval₂_map]⟩
  have := Ideal.mem_map_of_mem (map (σ := Fin N) ψ) (a j)
  rwa [map_mul] at this
end binary_lie_comparison_property
open binary_lie_comparison_property in
theorem analytic_polynomial_criterion_3 : polynomial_system_jacobian_and_base_change := by
  intro N A J _ _ G
  refine ⟨fun k _ φ x => ⟨affine_ratio_cover_compatibility, fun o => ⟨tangent_iff_bounded_degree_tests o, fun n w fr => ?_⟩⟩, fun d h => ⟨fun f hf => height_bound_reindex h hf, fun f hf => homogeneous_component_mem_span h hf, fun f hf k hk => ?_⟩,
    fun d c h ι κ => det_is_homogeneous _ fun i j => (h _).pderiv, fun B _ ψ => ⟨generated_ideal_base_change ψ, fun c => map_derivation_minor ψ, fun c => ⟨fun h k _ φ x o => ?_, polynomial_family_bound_map_1 ψ⟩, ?_⟩⟩
  · have r := exi_111 (Matrix.of fun j i => eval₂ φ x (pderiv i (G j))) fr.1 fun v =>
      ((Set.ext_iff.1 fr.2 v).trans (tangent_iff_bounded_degree_tests o v)).trans funext_iff.symm
    rw [Fintype.card_fin] at r
    have r' := Nat.eq_sub_of_add_eq r
    simp only [eval_jacobian_minor_1]
    exact ⟨by omega, extend_derivation_family _ r', det_submatrix_eq_zero_of_rank _ r'⟩
  · have := comp h hf k
    rwa [homogeneousComponent_eq_self hk] at this
  · obtain ⟨ι, κ, a⟩ := h k _ x ((series_evaluation_base_change_iff ψ).1 o)
    exact ⟨ι, κ, by rwa [map_derivation_minor, eval₂_map]⟩
  · rintro n d a b ⟨h, s, e, γ, c1, c2⟩
    refine ⟨fun j => (h j).map ψ, polynomial_family_bound_map_1 ψ s, e, fun l S => map ψ (γ l S), fun l S => (c1 l S).map ψ, fun k _ φ x x0 hx => ?_⟩
    have o : power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) φ x := ⟨x0, hx⟩
    have o' := (series_evaluation_base_change_iff ψ).1 o
    obtain ⟨w, c, li, sp, c0, v⟩ := c2 k (φ.comp ψ) x x0 o'.2
    refine ⟨w, c, li, sp.trans (Set.ext fun u => ?_), c0, fun l S => (eval₂_map _ _ _ _).trans (v l S)⟩
    rw [tangent_iff_bounded_degree_tests o, tangent_iff_bounded_degree_tests o']
    simp only [eval_eq_zero_of_aeval_eq_zero_of_indep, pderiv_map, eval₂_map]
end ProjectiveVarieties_1
