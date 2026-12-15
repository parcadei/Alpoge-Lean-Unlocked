module
public import P.DegreeGrowthMono_M08269
public import P.Cone_M69962
public import P.IdealResolutionAugmentation_M91420
public import P.WeightedWittFormsVarPow_M97741
public import P.PolynomialCertificateConditionHolds_M52619
public import P.FiniteSubmodulePrinciple_M28447
public import P.WeightedMonomialSupport_M12893
public import P.WeightEqZeroIff_M30624
public import P.CoeffEvalEqWeightedComponent_M38869
public import P.WeightZeroImpliesConstant_M40898
public import P.MultivariatePolynomialBound_M90664
public import P.AevalReindexedSumVariables_M95328
public import P.WittAevalMap_M05379

@[expose] public section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial valuation_level_condition

def polynomial_size_sequence (s p₁ b : ℕ) : ℕ → ℕ := fun _ => polynomial_size_cutoff p₁ b s

theorem primrec_polynomial_bound_2 :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => polynomial_size_sequence x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrec_polynomial_size_cutoff.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem computable_polynomial_parameter_1 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => polynomial_size_sequence x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrec_polynomial_bound_2.to_comp

theorem polynomial_condition_sq {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.polynomial_complexity_bound_11 (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem prime_field_relation : polynomial_family_hypothesis_1 :=
  multivariate_polynomial_criterion_25 weighted_polynomial_reduction polynomial_ideal_condition_6

theorem prime_field_specialization_1 : exists_nonzero_witt_constant_of_weight := multivariate_polynomial_bound_15 polynomial_field_condition_7

theorem prime_field_polynomial_bound_1 : polynomial_family_reduction := multivariate_polynomial_relation_10 finite_submodule_principle

theorem weierstrass_height_estimate : uniform_degree_bound_condition weierstrass_height_bound :=
  weierstrass_height_estimate_of_prime_bounds polynomial_certificate_condition_holds auxiliary_polynomial_estimate_2 prime_field_relation prime_field_specialization_1
    prime_field_polynomial_bound_1

theorem polynomial_parameter_specification : weighted_witt_polynomial_bound_condition polynomial_size_cutoff :=
  polynomial_bound_of_weierstrass_height_1 weierstrass_height_estimate

theorem weierstrass_height_bound_spec : weighted_witt_polynomial_growth_condition weierstrass_height_bound :=
  weierstrass_height_bound_spec_1 prime_field_relation prime_field_specialization_1 prime_field_polynomial_bound_1

theorem cone_integrality_criterion (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.exists_weighted_homogeneous_reduction_data g e b p₁) : 𝒞.polynomial_degree_growth_condition g e b (polynomial_size_sequence s p₁ b) :=
  weierstrass_height_estimate 𝒞 g e b b p₁ (s * s) hg hA
    (polynomial_condition_sq hη hq) le_rfl (.inl rfl)

theorem exists_uniform_height_condition {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.exists_weighted_homogeneous_reduction_data g (g * matrix_size_bound_3 g - 2) b p₁) (hc : 𝒞.polynomial_complexity_bound_11 c)
    (hb : b ≤ b') : 𝒞.polynomial_degree_growth_condition g (g * matrix_size_bound_3 g - 2) b' fun _ => weierstrass_height_bound p₁ b' c :=
  weierstrass_height_estimate 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (lt_mul_matrix_size_sub_two hg)))

theorem cone_extension_divisibility {𝒞 : Cone} (E : 𝒞.HomogeneousConeExtension)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (h_exists_135 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.con_100.exists_weighted_homogeneous_reduction_data g (g * matrix_size_bound_3 g - 2) b p₁) (hs : 𝒞.jacobian_level_condition s)
    (hb : b ≤ b') :
    𝒞.polynomial_degree_growth_condition g (g * matrix_size_bound_3 g - 2) b' fun _ => polynomial_size_cutoff (max p₁ N) b' s := by
  refine degree_growth_mono (fun _ => ?_) (cone_extension_of_saturation E hN h_exists_135 hΔ
    (exists_uniform_height_condition hg hA
      (cone_bound_extension E (jacobian_level_square hs)) hb))
  unfold polynomial_size_cutoff weierstrass_height_bound
  omega

end w_arith.AbelianHeights_1.ExplicitInequalities_1
