module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open ApproximateRootTranslations

variable {p g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

private theorem derivation_frobenius_mul [Fact p.Prime] [CharP K' p] (D : Derivation R' K' K')
    (x y : K') : D (x ^ p * y) = x ^ p * D y := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K',
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero, smul_eq_mul]

private theorem derivation_algebra_map_mul_1 (D : Derivation R' K' K') (r : R') (x : K') :
    D (algebraMap R' K' r * x) = algebraMap R' K' r * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private theorem weighted_sum_comm_mul {α β T : Type} [CommRing T] [Fintype α] [Fintype β]
    (f : α → T) (x : β → T) (q : α → β → T) :
    ∑ i, f i * ∑ a, x a * q i a = ∑ a, x a * ∑ i, f i * q i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {𝒟 : ApproximateRootTranslations g n n' ι B S R K} {h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K'}

private theorem frobenius_matrix_action [Fact p.Prime] [CharP K' p] (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (c : Fin g)
    (z : K) : h_arg_11444.field c (φ.onFun z) ^ p =
      ∑ a, algebraMap R' K' (φ.matrix c a) ^ p * φ.onFun (𝒟.field a z) ^ p := by
  rw [φ.field_on_fun, sum_pow_char]
  simp [Algebra.smul_def, mul_pow]

private theorem monic_relation_power_basis [Fact p.Prime] [CharP K' p] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)
    (ρ : S →+* K') (X : Fin g → K') (hX : ∀ v, ∑ a, ρ (𝒟.coordinate_derivations_1 a v) ^ p * X a = 0)
    (a : Fin g) : X a = 0 := by
  obtain ⟨m, u, v, -, hd⟩ := 𝒟.dual 𝒟.origin a
  have key : X a = ∑ i, ρ (u i) ^ p * ∑ b, ρ (𝒟.coordinate_derivations_1 b (v i)) ^ p * X b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← mul_pow, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← sum_pow_char, ← map_sum, hd]
    simp [apply_ite ρ, ite_pow, (Fact.out : p.Prime).ne_zero]
  rw [key]
  simp [hX]

theorem prime_modular_submodule_criterion : prime_congruence_condition_2 := by
  intro h_ne_zero_976 p _ g n n' ι B S R K B' S' R' K' I _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒟 h_arg_11444 φ ε δ ϖ ε' δ'
    h_loc_19683 t w hϖ hφ hε hδ a
  choose h_loc_15714 hlift complex_function_pairing using hϖ
  obtain ⟨η, hη, h_le_7318, h_arg_7653, h_arg_10712⟩ := hφ
  let h : S → K' := fun v =>
    algebraMap R' K' w * η v - ∑ i, algebraMap R' K' (t i) * φ.onFun (h_loc_15714 i v)
  have h_loc_14253 : FrobeniusDerivation p (φ.onFun.comp 𝒟.red) 0 h := by
    have := (hη.expansion_const_mul (algebraMap R' K' w)).fg_adjoin_and_is_transcendence_basis (FrobeniusDerivation.pol_100 Finset.univ
      (fun i => algebraMap R' K' (t i)) _ _ fun i _ => (hlift i).is_frobenius_derivation.map φ.onFun)
    convert this using 1
    simp only [φ.on_fun_algebra_map, ← map_mul, ← map_sum, hε, sub_self]
  have hB : ∀ b, h (algebraMap B S b) = 0 := fun b => by
    simp only [h, h_le_7318, (hlift _).map_algebraMap, φ.on_fun_algebra_map, ← map_mul, ← map_sum,
      hδ, sub_self]
  obtain ⟨γ, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_16179⟩ := h_ne_zero_976 p g n n' ι B S R K K' 𝒟 (φ.onFun.comp 𝒟.red) h h_loc_14253 hB
  have hγ : γ a ∈ h_arg_11444.exists_polynomial_of_independent_ratios n := fun c => by
    obtain ⟨m, u, v, huv, hd⟩ := 𝒟.dual c a
    rw [h_loc_16179 a m u v hd, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem (pow_mem (φ.maps_to_parameter_fiber c _ (𝒟.reduction_mem_chart c _ (huv i).1)) p) ?_
    simp only [h, mul_sub, Finset.mul_sum, mul_left_comm (h_arg_11444.pole c ^ n)]
    refine sub_mem (mul_mem (algebraMap_mem _ _) (h_arg_7653 c _ (huv i).2))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (algebraMap_mem _ _) ?_)
    rw [← φ.map_pole, ← map_pow, ← map_mul]
    exact φ.maps_to_parameter_fiber c _ ((hlift j).pole_pow_mul_deriv_mem c _ (huv i).2)
  have hx : ∀ v a', φ.onFun.comp 𝒟.red (𝒟.coordinate_derivations_1 a' v) = φ.onFun (𝒟.field a' (𝒟.red v)) :=
    fun v a' => by rw [RingHom.comp_apply, 𝒟.action_red]
  have hε' : ∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.map_additive_coeffs (ε i)) =
      algebraMap R' K' w * algebraMap R' K' ε' := by
    simp only [← map_mul, ← map_sum, hε]
  have key : ∀ v b, ∑ a', φ.onFun.comp 𝒟.red (𝒟.coordinate_derivations_1 a' v) ^ p *
      (algebraMap R' K' w * ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (h_loc_19683 c : Fin g → K') b -
        ∑ i, algebraMap R' K' (t i) *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        h_arg_11444.field b (γ a')) = 0 := by
    intro v b
    simp only [hx]
    have e1 : h_arg_11444.field b (h v) = algebraMap R' K' w * h_arg_11444.field b (η v) -
        ∑ i, algebraMap R' K' (t i) * h_arg_11444.field b (φ.onFun (h_loc_15714 i v)) := by
      simp only [h, map_sub, map_sum, derivation_algebra_map_mul_1]
    have e2 : h_arg_11444.field b (h v) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p * h_arg_11444.field b (γ a') := by
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad v, map_sum]
      simp only [derivation_frobenius_mul, hx]
    have spe_100 : ∀ i, h_arg_11444.field b (φ.onFun (h_loc_15714 i v)) + algebraMap R' K' (φ.map_additive_coeffs (ε i)) *
        φ.onFun (𝒟.red v) ^ (p - 1) * h_arg_11444.field b (φ.onFun (𝒟.red v)) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) := by
      intro i
      rw [φ.field_on_fun, φ.field_on_fun]
      simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := congrArg φ.onFun (complex_function_pairing i v d)
      simp only [map_add, map_mul, map_pow, map_sum, φ.on_fun_algebra_map] at this
      simp only [mul_left_comm _ (algebraMap R' K' (φ.matrix b d)), ← Finset.mul_sum]
      linear_combination algebraMap R' K' (φ.matrix b d) * this
    have h_loc_11365 : ∑ i, algebraMap R' K' (t i) * h_arg_11444.field b (φ.onFun (h_loc_15714 i v)) =
        ∑ i, algebraMap R' K' (t i) * ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        (∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.map_additive_coeffs (ε i))) *
          (φ.onFun (𝒟.red v) ^ (p - 1) * h_arg_11444.field b (φ.onFun (𝒟.red v))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← spe_100 i]; ring
    have finite_prime_condition_of_max_valuation_diff : ∑ c, h_arg_11444.field c (φ.onFun (𝒟.red v)) ^ p * (h_loc_19683 c : Fin g → K') b =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (h_loc_19683 c : Fin g → K') b := by
      simp only [frobenius_matrix_action, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have integral_polynomial_hypothesis_of_aux_conditions := weighted_sum_comm_mul (fun i => algebraMap R' K' (t i))
      (fun a' => φ.onFun (𝒟.field a' (𝒟.red v)) ^ p)
      fun i a' => ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (algebraMap R' K' w),
      ← Finset.mul_sum]
    linear_combination integral_polynomial_hypothesis_of_aux_conditions + e2 - e1 + h_loc_11365 - (φ.onFun (𝒟.red v) ^ (p - 1) *
      h_arg_11444.field b (φ.onFun (𝒟.red v))) * hε' - algebraMap R' K' w * h_arg_10712 v b -
      algebraMap R' K' w * finite_prime_condition_of_max_valuation_diff
  refine ⟨⟨γ a, hγ⟩, ?_⟩
  ext b
  have hX := monic_relation_power_basis 𝒟 _ _ (key · b) a
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, map_pow,
    Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
    RootTranslationMorphism_1.push, SetLike.mk_smul_mk, translation_linear_map, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, Pi.add_apply]
  linear_combination hX

end w_arith.AbelianHeights_1.valuation_level_condition
