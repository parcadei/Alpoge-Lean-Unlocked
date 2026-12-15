import P.GermDvdOfPrincipalIdeal_M15366
import P.EqOfTranslationInvariant_M70956
import P.ThetaSeriesPeriodicTransform_M35693
import P.SemilinearDegreeTransfer_M62341
import P.NormPhaseMulCoeff_M16839
import P.ExistsUniformTraceBound_M57288

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

private theorem ne_zero_of_dimension_bound {g M : ℕ} (h : matrix_dimension_bound_1 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) h).ne'

private theorem aeval_map_power_series {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem polynomial_reduction_property_3 : polynomial_reduction_condition_4 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero (ne_zero_of_dimension_bound hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [theta_value_factorization hτ.1]
    exact mul_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, scalar_eq_zero_of_tangent_relation, proper, -⟩ := exists_periodic_cone_chart hL h₄
    rw [← cone] at h ⊢
    exact X.polynomial_relations_of_system_labels scalar_eq_zero_of_tangent_relation (proper χ hχ) h₀ h

theorem polynomial_lifting_condition_holds_1 : polynomial_lifting_condition_6 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := exists_periodic_cone_chart hL h₄
  rw [← cone]
  refine X.fourier_expansion_linear_relation ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact theta_series_periodic_transform (ne_zero_of_dimension_bound hL) b

theorem polynomial_field_property_4 : polynomial_family_condition_55 := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := ne_zero_of_dimension_bound hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := is_primitive_root_ex_two_div_square hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, perturbed_intersection_bound, twist⟩ := relation_preserving_permutation hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (polynomial_reduction_property_3 g M hL h₄ _).1 hy
  refine (polynomial_reduction_property_3 g M hL h₄ _).2 ⟨⟨σ ∘ χ, perturbed_intersection_bound χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (polynomial_size_majorant (polynomial_size_bound_of_two_parameters g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := eval_eq_zero_of_coeff_vanish s (a := theta_power_series M (ζ ^ n)) (y := y)
    (n := polynomial_size_bound_of_two_parameters g M ^ 3 * polynomial_size_majorant (polynomial_size_bound_of_two_parameters g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (polynomial_lifting_condition_holds_1 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (map_theta_power_series i _), aeval_map_power_series, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (polynomial_lifting_condition_holds_1 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, map_theta_power_series, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem computable_polynomial_size_bound {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => polynomial_size_bound_of_two_parameters (g x) (M x) := by
  unfold polynomial_size_bound_of_two_parameters
  fun_prop

theorem computable_binary_polynomial_size_bound : Computable₂ polynomial_size_bound_of_two_parameters :=
  computable_polynomial_size_bound Computable.fst Computable.snd

end NumberFieldEmbeddings_1
