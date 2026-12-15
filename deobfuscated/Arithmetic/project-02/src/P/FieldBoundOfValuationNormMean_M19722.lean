import P.ExistsGeneratingFinsetContaining_M80310
import P.FiniteSupportFieldCondition_M06217

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

theorem field_bound_of_valuation_norm_mean (ad : ValuationNormMeanHypotheses) : finsupp_field_condition := by
  intro L Ω F _ _ _ _ _ _ t ht X
  obtain ⟨S, hx, hS⟩ := indexed_field_extension_principle.PolynomialExtension_3.exists_generating_finset_containing Ω F X.x
  obtain ⟨s, hs⟩ := indexed_field_extension_principle.PolynomialExtension_3.exists_finite_set_for_automorphism_lift Ω F S hS
  have lv := (ad.mean L Ω t ht).level ⟨⊥, inferInstance⟩
  obtain ⟨N, -, hN, -⟩ := lv s
  choose j derivation_coordinate_eq_sum deriv_eq_sub_base_value using fun γ : Ω ≃ₐ[N.1] Ω => hs γ.toRingEquiv fun c hc => γ.commutes ⟨c, hN c hc⟩
  have fin : ∀ f : F, ∃ u : Finset Ω, ∀ a a' : F ≃+* F, (∀ z ∈ S, a z = a' z) →
      (∀ c ∈ u, a (algebraMap Ω F c) = a' (algebraMap Ω F c)) → a f = a' f := fun f => by
    induction (hS ▸ IntermediateField.mem_top : f ∈ _) using IntermediateField.adjoin_induction with
    | mem z hz => exact ⟨∅, fun _ _ h _ => h z hz⟩
    | algebraMap c => exact ⟨{c}, fun _ _ _ h => h c (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, wed_100⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_add, map_add, hu a a' h fun c hc => h' c (by simp [hc]), wed_100 a a' h fun c hc => h' c (by simp [hc])]⟩
    | inv x _ hx => exact hx.imp fun u hu a a' h h' => by rw [map_inv₀, map_inv₀, hu a a' h h']
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, wed_100⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_mul, map_mul, hu a a' h fun c hc => h' c (by simp [hc]), wed_100 a a' h fun c hc => h' c (by simp [hc])]⟩
  choose u hu using fin
  refine ⟨⟨N, X, MonoidHom.mk' j fun γ γ' => RingEquiv.ext fun f => hu f _ _ (fun z hz => ?_) fun c _ => ?_, derivation_coordinate_eq_sum,
    fun γ => deriv_eq_sub_base_value γ _ hx, fun f => ?_⟩, rfl⟩
  · rw [RingAut.mul_apply, deriv_eq_sub_base_value _ z hz, deriv_eq_sub_base_value _ z hz, deriv_eq_sub_base_value _ z hz]
  · rw [RingAut.mul_apply, derivation_coordinate_eq_sum, derivation_coordinate_eq_sum, derivation_coordinate_eq_sum]
    rfl
  · obtain ⟨N', -, h, -⟩ := lv (u f)
    exact ⟨N', fun γ hγ => hu f (j γ) 1 (deriv_eq_sub_base_value γ) fun c hc => (derivation_coordinate_eq_sum γ c).trans (congrArg _ (hγ c (h c hc)))⟩

theorem field_condition_of_presentation (h : finsupp_field_condition) (s : exists_integral_projective_local_section) (c : presentation_parameter_condition) : valuation_mean_condition := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b
  obtain ⟨C, rfl⟩ := h L Ω F t ht X
  obtain ⟨S, M, hM, hB, -⟩ := s L Ω F t ht hg C b
  exact ⟨S, M, hM, hB, c L Ω F t ht hg C.X b S M hM⟩

end w_arith.IntermediateFieldIndependence_2
