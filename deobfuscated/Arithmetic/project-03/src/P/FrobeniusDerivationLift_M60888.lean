module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def lift_analytic_coordinates (p : ℕ) (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem frobenius_derivation_lift [hp : Fact p.Prime] [CharP K p] (h_exists_185 : derivation_compare_local_sections_1)
    (𝒟 : ApproximateRootTranslations g n n' ι B S R K) {ε : R} {δ' : S → K}
    (prime_measure_eq_3 : FrobeniusDerivation p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    FrobeniusDerivation p 𝒟.red 0 (lift_analytic_coordinates p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := h_exists_185 p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [lift_analytic_coordinates, map_add, prime_measure_eq_3.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have ten_101 : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [lift_analytic_coordinates, map_mul, prime_measure_eq_3.map_mul, map_add, Derivation.leibniz, ten_101,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem lift_apply_algebra_map (𝒟 : ApproximateRootTranslations g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (prime_measure_eq_3 : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : lift_analytic_coordinates p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [lift_analytic_coordinates, 𝒟.residue_expansion_of_constant, prime_measure_eq_3]

private theorem pole_pow_mul_lift_mem_chart (𝒟 : ApproximateRootTranslations g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (prime_measure_eq_3 : 𝒟.CompatibleReductionLift p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (wed_100 : v ∈ 𝒟.local_ideal_lift c) : 𝒟.pole c ^ n' * lift_analytic_coordinates p 𝒟 ε δ' b v ∈ 𝒟.exists_chart_for_parameter_fiber c := by
  have hx := 𝒟.reduction_mem_chart c v wed_100
  rw [lift_analytic_coordinates, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.homogeneous_coordinate_mem c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.field_mem_fiber b c _ hx)))
    (𝒟.pole_pow_mul_mem_chart b c (prime_measure_eq_3.pole_pow_mul_deriv_mem c v wed_100))

theorem polynomial_lifting_estimate : auxiliary_polynomial_condition_1 := by
  intro h_exists_185 parabolic_lie_automorphism_exp_of_nilpotent_ad p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' prime_measure_eq_3
  choose γ hγ h_loc_16134 using fun b => parabolic_lie_automorphism_exp_of_nilpotent_ad p g n n' ι B S R K K 𝒟 𝒟.red
    (lift_analytic_coordinates p 𝒟 ε δ' b) (frobenius_derivation_lift h_exists_185 𝒟 prime_measure_eq_3.is_frobenius_derivation b)
    (lift_apply_algebra_map 𝒟 prime_measure_eq_3.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.exists_polynomial_of_independent_ratios n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [h_loc_16134 b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.reduction_mem_chart c _ (huv i).1) p)
      (pole_pow_mul_lift_mem_chart 𝒟 prime_measure_eq_3 b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', prime_measure_eq_3, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.action_red]

end w_arith.AbelianHeights_1.valuation_level_condition
