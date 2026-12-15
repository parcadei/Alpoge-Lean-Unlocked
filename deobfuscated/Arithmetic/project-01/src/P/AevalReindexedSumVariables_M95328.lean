module

public import P.PolynomialFamilyHypothesis_M62118

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def auxiliary_graph_polynomial (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem weighted_homogeneous_graph_polynomial (c : 𝒞.θ → k) :
    (auxiliary_graph_polynomial c).IsWeightedHomogeneous 𝒞.weighted_norm_mul_le 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.weighted_norm_mul_le (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.weighted_norm_mul_le (.inl a))
    rw [zero_add] at h
    exact h

private theorem aeval_reindexed_sum_variables {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (auxiliary_graph_polynomial c) = ∑ a, c a • z (.inl a) := by
  simp [auxiliary_graph_polynomial, Algebra.smul_def]

theorem multivariate_polynomial_relation_10 : polynomial_elimination_condition_53 := by
  intro h_ne_165 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := h_ne_165 k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (constant_degree_atlas 𝒞) (auxiliary_graph_polynomial c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [eval_rename_constant_degree, aeval_reindexed_sum_variables]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((rename_weighted_homogeneous p
      (weighted_homogeneous_graph_polynomial c)).pow m).mul (hP.homogeneous f)
  · exact (weighted_degree_mul_le_of_weight_zero
      (by simpa using (rename_weight_zero _).pow m) _).trans
      (hP.polynomial_cost_le_iterate f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, coeff_zero_pow_mul ht, hP.scale S y hy f t ht]

end w_arith.AbelianHeights_1.ExplicitInequalities_1
