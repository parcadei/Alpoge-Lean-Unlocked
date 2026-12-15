import P.AnalyticLocalSection_M94713

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial

theorem h_arg_3915.exists_quartic_duplication_matrix (lp : analytic_relation_condition) {N c : ℕ} {K J : Type} [Field K] [IsAlgClosed K] (G : J → is_polynomial_map N K) (hG : polynomial_map_family_bound c G)
    (f : is_polynomial_map N K) (h : ∀ x : Fin N → K, x ≠ 0 → (∀ j, eval x (G j) = 0) → eval x f = 0) : IsSaturated_1 (gen G) f := by
  intro l
  have m : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  have r : X l * f ∈ (gen G).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    show eval x (X l * f) = 0
    rw [map_mul, eval_X]
    by_cases z : x = 0
    · rw [z, Pi.zero_apply, zero_mul]
    · rw [h x z fun j => hx _ (m j), mul_zero]
  let Q : Ideal (is_polynomial_map N K) := Submodule.comap (LinearMap.mulRight (is_polynomial_map N K) f) (gen G)
  have q : X l ∈ Q.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hx' : ∀ p : is_polynomial_map N K, p * f ∈ gen G → eval x p = 0 := fun p a => hx p a
    have on : ∀ p ∈ gen G, eval x p = 0 := fun p a => hx' p (Ideal.mul_mem_right _ _ a)
    show eval x (X l) = 0
    by_contra n
    obtain ⟨ι, κ, u, h1, h2⟩ := hG K (RingHom.id K) x ⟨fun z => n (by rw [z, eval_X, Pi.zero_apply]), on⟩
    replace h2 : eval x (u * row_100 G ι κ) ≠ 0 := h2
    rw [map_mul] at h2
    obtain ⟨P, hP, e⟩ := lp N c K (G ∘ ι) κ x (fun i => on _ (m _)) (right_ne_zero_of_mul h2)
    have l1 : gen G ≤ P := Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (e _).2 ⟨u, left_ne_zero_of_mul h2, h1 j⟩)
    have exists_square_decomposition_of_quartic : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)
    obtain ⟨v, v0, wed_100⟩ := (e _).1 (hP.radical_le_iff.2 l1 r)
    have z := hx' (v * X l) (by rw [mul_assoc]; exact exists_square_decomposition_of_quartic wed_100)
    rw [map_mul] at z
    exact mul_ne_zero v0 n z
  exact q

theorem analytic_polynomial_condition_of_local_tests : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → analytic_relation_condition → analytic_polynomial_condition := by
  intro _ gb fb lp N c k J _ _ G hG f K _ _ φ h l
  let _ : Algebra k K := φ.toAlgebra
  obtain ⟨g1, -, -, level_subgroup_of_matrix_and_polynomial⟩ := gb N k J G
  obtain ⟨e, he⟩ := h_arg_3915.exists_quartic_duplication_matrix lp (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (((level_subgroup_of_matrix_and_polynomial K φ).2.2.1 c).2 hG) (map φ f) (fun x z a => (eval_map φ x f).trans
    (h x ((g1 K φ x).1.2 ⟨z, fun j => (eval_map φ x (G j)).symm.trans (a j)⟩))) l
  refine ⟨e, (fb N k K (gen G)).1.le ?_⟩
  rw [(level_subgroup_of_matrix_and_polynomial K φ).1] at he
  show map φ (X l ^ e * f) ∈ (gen G).map (map φ)
  rwa [map_mul, map_pow, map_X]

end ProjectiveVarieties_1
