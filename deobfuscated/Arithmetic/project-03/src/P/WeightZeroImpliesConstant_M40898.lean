module
public import P.PolynomialFamilyHypothesis_M62118

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem weight_zero_implies_constant {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : RelationTerm 𝒞.depth} (wed_100 : 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = constant_degree_atlas 𝒞 (.inr y) := by
  rcases relation_term_cases v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [constant_degree_atlas, Cone.weighted_norm_mul_le] at wed_100
  · exact ⟨y, by simpa [constant_degree_atlas, Cone.weighted_norm_mul_le] using wed_100, rfl⟩
  · simp [cone_relation_term, Cone.weighted_norm_mul_le, hp.ne'] at wed_100

theorem multivariate_polynomial_criterion_25 : polynomial_system_condition_29 := by
  classical
  intro h_loc_3178 matrix_field_condition 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let coordinate_lift_mul_vec : RelationTerm 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => constant_degree_atlas 𝒞 (.inr y)
  have hs : ∀ v : RelationTerm 𝒞.depth, 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (coordinate_lift_mul_vec v).Monic ∧ v.1.2 = 0 := by
    intro v wed_100
    obtain ⟨y, hy, rfl⟩ := weight_zero_implies_constant hp wed_100
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom exists_weighted_homogeneous_monic_relation h_loc_9611 com_102 using fun f =>
    h_loc_3178 _ k _ (fun v => v.1.2) coordinate_lift_mul_vec s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (coordinate_lift_mul_vec v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (constant_degree_atlas_injective 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have exi_115 : ∀ (S : Type) [CommRing S] [Algebra k S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine com_102 f S _ fun v wed_100 => ?_
    obtain ⟨z, hz, rfl⟩ := weight_zero_implies_constant hp wed_100
    exact matrix_field_condition 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (S : Type) [CommRing S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.DifferentialGenericPoint y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => aeval_constant_coeff_eq_zero (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (h_loc_9611 f).trans (hP.polynomial_cost_le_iterate f), fun j => ?_, ?_, ?_⟩,
    fun f => (exists_weighted_homogeneous_monic_relation f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [exi_115 k (x j) (exists_ad_nilpotent_eigenvector_of_row_pairings k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [exi_115 S y (exists_ad_nilpotent_eigenvector_of_row_pairings S y hy), exi_115 S y (exists_ad_nilpotent_eigenvector_of_row_pairings S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [exi_115 S _ (by simpa only [coeff_zero_pow_mul ht] using exists_ad_nilpotent_eigenvector_of_row_pairings S y hy), exi_115 S y (exists_ad_nilpotent_eigenvector_of_row_pairings S y hy)]
    exact hP.scale S y hy f t ht

end w_arith.AbelianHeights_1.ExplicitInequalities_1
