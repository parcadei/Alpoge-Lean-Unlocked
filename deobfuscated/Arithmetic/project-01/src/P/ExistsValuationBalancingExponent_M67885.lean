import P.SemilinearDegreeTransfer_M02351
import P.PolynomialReductionProperty_M84460

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private theorem aeval_map_power_series {L σ ι : Type} [CommRing L] (i : K →+* L) (a : ι → MvPowerSeries σ K)
    (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem coprime_of_root_image (hM : M ≠ 0) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) :
    n.Coprime M :=
  have prim := is_primitive_root_ex_two_div_square hM
  (Nat.coprime_pow_right_iff two_pos _ _).1 ((prim.pow_iff_coprime (by positivity) n).1
    (hs ▸ ((hi ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective))

theorem exists_twisted_theta_presentation (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2))
    (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : Adj_101 Ω) {y : Der_100 g M → K} (hy : is_etale_polynomial_presentation i y (theta_value_at_level M Ω)) :
    ∃ W, Adj_101 W ∧ is_etale_polynomial_presentation s y (twisted_theta_family M n W 0) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  obtain ⟨σ, ε, hε, perturbed_intersection_bound, twist, theta⟩ := theta_series_specialization (g := g) hM h₄ (coprime_of_root_image hM hi hs)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := hy
  have hy : i ∘ y ∈ residue_function_set g M := ⟨Ω, h, κ⁻¹, inv_ne_zero infinite_place_bounds_1, by rw [hκ, inv_smul_smul₀ infinite_place_bounds_1]⟩
  suffices key : (fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c))) ∈ residue_function_set g M by
    obtain ⟨W, hW, c, c₀, e⟩ := key
    refine ⟨W, hW, c⁻¹, inv_ne_zero c₀, funext fun b => ?_⟩
    have e' := congrFun e (σ b)
    simp only [Equiv.symm_apply_apply, inv_mul_eq_iff_eq_mul₀ (ε₀ b), Pi.smul_apply, smul_eq_mul] at e'
    rw [theta W 0 b hW, Pi.smul_apply, Function.comp, e', smul_eq_mul, mul_left_comm c⁻¹, inv_mul_cancel_left₀ c₀]
    rfl
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (polynomial_reduction_property_3 g M hL h₄ _).1 hy
  refine (polynomial_reduction_property_3 g M hL h₄ _).2 ⟨⟨σ ∘ χ, perturbed_intersection_bound χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (ArithmeticAnalysis.polynomial_size_majorant (polynomial_size_bound_of_two_parameters g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := ArithmeticAnalysis.eval_eq_zero_of_coeff_vanish s (a := theta_power_series M ζ) (y := y)
    (n := polynomial_size_bound_of_two_parameters g M ^ 3 * ArithmeticAnalysis.polynomial_size_majorant (polynomial_size_bound_of_two_parameters g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (polynomial_lifting_condition_holds_1 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hi, ← funext (map_theta_power_series i _), aeval_map_power_series, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (polynomial_lifting_condition_holds_1 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, map_theta_power_series, hs, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

theorem exists_valuation_balancing_exponent (hM : M ≠ 0) (i s : K →+* ℂ) (h : ∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) :
    ∃ (ζ : K) (n : ℕ), n.Coprime M ∧ i ζ = ex (2 / M ^ 2) ∧ s ζ = ex (2 / M ^ 2) ^ n := by
  obtain ⟨ζ, hζ⟩ := h
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := is_primitive_root_ex_two_div_square hM
  obtain ⟨m, -, hm⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hm
  obtain ⟨n, -, hn⟩ := prim.eq_pow_of_pow_eq_one
    (((hm ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective).pow_eq_one
  exact ⟨_, n, coprime_of_root_image hM hm hn.symm, hm, hn.symm⟩

end NumberFieldEmbeddings_1
