module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem local_ideal_mem_overlap (𝒟 : ApproximateRootTranslations g n n' ι B S R K) {e : K} {η : S → K}
    (hη : FrobeniusDerivation p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.local_ideal_lift c', η w ∈ 𝒟.exists_chart_for_parameter_fiber c')
    {v : S} (wed_100 : v ∈ 𝒟.local_ideal_lift c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, h_loc_12933, θ, hθ, h_loc_4075⟩ := 𝒟.exists_mul_mem c c' v wed_100
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, h_loc_4075, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.chart_le_overlap_1 c c' (hreg _ h_loc_12933))
    (mul_mem (pow_mem (𝒟.chart_le_overlap c c' (𝒟.reduction_mem_chart c v wed_100)) p)
      (𝒟.chart_le_overlap_1 c c' (hreg τ hτ))))

theorem polynomial_prime_estimate_5 : theta_embedding_condition := by
  intro hloc parabolic_lie_automorphism_exp_of_nilpotent_ad p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose h_loc_14517 h_loc_23814 using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have h_loc_14253 : ∀ c, FrobeniusDerivation p 𝒟.red 0 fun v => h_loc_14517 c v - h_loc_14517 o v := fun c => by
    have := (h_loc_23814 c).1.fg_adjoin_and_is_transcendence_basis (h_loc_23814 o).1
    rwa [sub_self] at this
  choose k hk h_loc_16134 using fun c => parabolic_lie_automorphism_exp_of_nilpotent_ad p g n n' ι B S R K K 𝒟 𝒟.red _ (h_loc_14253 c) fun b => by
    rw [(h_loc_23814 c).2.1, (h_loc_23814 o).2.1, sub_self]
  have h_loc_19198 : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [h_loc_16134 c a m u v hu, h_loc_16134 c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.chart_le_overlap c c' (𝒟.reduction_mem_chart c _ (huv i).1)) p)
      (sub_mem (𝒟.chart_le_overlap c c' ((h_loc_23814 c).2.2 _ (huv i).2))
        (local_ideal_mem_overlap 𝒟 (h_loc_23814 c').1 (h_loc_23814 c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => h_loc_19198 a c c'
  refine ⟨fun v => h_loc_14517 o v + ∑ a, z a * 𝒟.red (𝒟.coordinate_derivations_1 a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (h_loc_23814 o).1.add (FrobeniusDerivation.pol_100 Finset.univ z (fun _ => 0) _ fun a _ =>
      frobenius_derivation_of_derivation 𝒟.red (𝒟.coordinate_derivations_1 a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(h_loc_23814 o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v wed_100
    have e : 𝒟.pole c ^ n * (h_loc_14517 o v + ∑ a, z a * 𝒟.red (𝒟.coordinate_derivations_1 a v) ^ p) =
        𝒟.pole c ^ n * h_loc_14517 c v -
          ∑ a, 𝒟.red (𝒟.coordinate_derivations_1 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.coordinate_derivations_1 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.coordinate_derivations_1 a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.coordinate_derivations_1 a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.homogeneous_coordinate_mem c) n) ((h_loc_23814 c).2.2 v wed_100)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.action_red]
    exact 𝒟.field_mem_fiber a c _ (𝒟.reduction_mem_chart c v wed_100)

end w_arith.AbelianHeights_1.valuation_level_condition
