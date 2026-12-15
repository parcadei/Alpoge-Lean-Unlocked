import P.RationalBoxApproximation_M61568
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 Eqv pairing_condition_of_abs_det_le)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
def even_theta_integrality_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (g : LocalSubgroupData D (S.C D)) => PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (ζ : ℂ) => IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : Pad_200 p),
  c < p → IntegralValuations_3.val_166 v → v.σ ζ = ζ → ∃ e : RationalMatrixAlgebraConditions D (S.C D) p, e.v = v ∧ e.toLocalSubgroupData = g
def prime_integrality_condition_2 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, integral_matrix_polynomial_bound.Lift a φ) ∧ ∀ φ, integral_matrix_polynomial_bound.Lift a φ →
  (e.exi_103 a φ).AffineRelationSystem p e.H e.μ ⊤ ∧ ∀ φ', integral_matrix_polynomial_bound.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, comm_ring_condition p A → Lift p ψ →
    ControlledFiberMap p e.H (e.exi_103 a φ) ψ x G → ControlledFiberMap p e.H (e.exi_103 a φ') ψ x G
def integral_prime_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 10)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D C p _} e c => (∀ S ∈ ({fib_100 D p, e.eventual_transform_set} ∪ {S | ∃ M, S = exists_subgroup_matrix_decomposition D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.eventual_transform_set ⊆ fib_100 D p ∧
  (∀ a ∈ fib_100 D p, (∃ N, matrix_level_condition N a) ∧ ∃ d α, Nat.Coprime d p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d α ∧ (skew_adjoint_of_hermitian_contraction p α)⁻¹ * a ∈ exists_subgroup_matrix_decomposition D p 3) ∧
  (∀ y y' u, C.GaloisLevelCompatibility e.v.σ y y' u → ∃ u' ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : complex_coordinate_condition D.n ℚ_[q.1.1]), MatrixReduction.IntegralMatrixRealization D q.1.1 h → ∃ τ ∈ e.eventual_transform_set,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : complex_coordinate_condition D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def prime_integral_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 11)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => (∀ P : WittCoordinateLift e, P.AffineRelationSystem → CompatibleValuationFamily P P ∧ (∃ E c x, EtaleSolution (⟨P.y, P.a, E⟩ : WittCoordinateLift e) c x 1) ∧
    (∃ Q b, CompatibleValuationFamily P Q ∧ CompatibleLevelCorrespondences Q 1 b) ∧ ∀ k ∈ exists_subgroup_matrix_decomposition D p 3, CompatibleValuationFamily P (P.exists_congruent_factor k) → k = 1) ∧
  (∀ P Q : WittCoordinateLift e, (Eq P Q → Eq Q P) ∧ (CompatibleValuationFamily P Q → CompatibleValuationFamily Q P ∧ (∀ T, CompatibleValuationFamily Q T ∨ Eq Q T → CompatibleValuationFamily P T) ∧
    ∀ η ∈ fib_100 D p, CompatibleValuationFamily (P.exists_congruent_factor η) (Q.exists_congruent_factor η))) ∧
  ∀ (P : WittCoordinateLift e) c x h, EtaleSolution P c x h → (∀ η ∈ e.eventual_transform_set, ∃ c' x' h', EtaleSolution (P.exists_congruent_factor η) c' x' h') ∧ (∀ Q c' x' h', CompatibleValuationFamily P Q → EtaleSolution Q c' x' h' →
      ∃ x'' h'', EtaleSolution Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, CompatibleValuationFamily P Q ∧ EtaleSolution Q c x' h') ∧ (∀ Q, CompatibleValuationFamily P Q → EtaleSolution Q c x h → Eq P Q) ∧
    ∀ η ∈ e.eventual_transform_set, ∀ c' x' h', EtaleSolution (P.exists_congruent_factor η) c' x' h' → ∃ k ∈ growth_subalgebra.G e.H ⊤ e.w.V.toSubring, RingBifiltration e.H e.μ k ∧ h = h' * k
def prime_integrality_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 13)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => (∀ P Q : WittCoordinateLift e, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P ∧ (∀ T, rational_matrix_point_condition Q T ∨ Eq Q T → rational_matrix_point_condition P T) ∧
    (∀ η ∈ e.eventual_transform_set, rational_matrix_point_condition (P.exists_congruent_factor η) (Q.exists_congruent_factor η)) ∧ (∀ g, rational_matrix_point_condition (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g)) ∧
    ∀ c x h c' x' h', EtaleSolution P c x h → EtaleSolution Q c' x' h' → IsUnit h → RingBifiltration e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : WittCoordinateLift e) h b, CompatibleLevelCorrespondences P h b → rational_matrix_point_condition P P ∧ (∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) ∧
    (∀ η ∈ e.eventual_transform_set, ∃ h', CompatibleLevelCorrespondences (P.exists_congruent_factor η) h' b ∧ e.transform_relation h h') ∧
    (∀ g ∈ growth_subalgebra.G e.H ⊤ ⊤, CompatibleLevelCorrespondences (P.exists_fraction_of_adjoin_eq g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', CompatibleLevelCorrespondences Q h' b' → (rational_matrix_point_condition P Q → b = b' ∧ e.transform_relation h h') ∧ (CompatibleValuationFamily P Q → ∃! g, g ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ rational_matrix_point_condition P (Q.exists_fraction_of_adjoin_eq g))) ∧
    ∀ Z, wit_100 e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', rational_matrix_point_condition P Q ∧ EtaleSolution Q c x h' ∧ RingBifiltration e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def level_correspondence_transport_by_sigma_pow : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 11)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ (f : ℕ) (P : WittCoordinateLift e), (∀ c x h, EtaleSolution P c x h → ∃ P', RationalAndLocalMatrixData (e.v.σ ^ f) P P') ∧
  ∀ P', RationalAndLocalMatrixData (e.v.σ ^ f) P P' → (∀ Q Q', RationalAndLocalMatrixData (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (CompatibleValuationFamily P Q → CompatibleValuationFamily P' Q') ∧ (rational_matrix_point_condition P Q → rational_matrix_point_condition P' Q')) ∧
    (∀ η ∈ e.eventual_transform_set, RationalAndLocalMatrixData (e.v.σ ^ f) (P.exists_congruent_factor η) (P'.exists_congruent_factor η)) ∧
    (∀ g, RationalAndLocalMatrixData (e.v.σ ^ f) (P.exists_fraction_of_adjoin_eq g) (P'.exists_fraction_of_adjoin_eq (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', RationalAndLocalMatrixData e.v.σ P' P'' → RationalAndLocalMatrixData (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, CompatibleLevelCorrespondences P h b → CompatibleLevelCorrespondences P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def prime_integrality_condition_3 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → WittCoordinateLift e) (a : ι → transform_compatible D.n (EventuallyRingHom p)),
  Ari_100 p M → (M * N * p) ^ c < s.card → θ ∈ fib_100 D p → (∀ i ∈ s, complex_line_coefficient (P i) γ ∧ CompatibleValuationFamily (P i) ((P i).exists_congruent_factor θ) ∧
    a i ∈ fib_100 D p ∧ matrix_level_condition 1 ((a i)⁻¹ * γ * a i) ∧ matrix_level_condition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ exists_subgroup_matrix_decomposition D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.eventual_transform_set ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ CompatibleValuationFamily ((P i).exists_congruent_factor η) (P j)
def frobenius_lift_with_prescribed_matrix : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 13)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ Λ (P : WittCoordinateLift e) h b h', CompatibleLevelCorrespondences P h b → e.transform_relation h h' → h' ∈ growth_subalgebra.G e.H Λ ⊤ →
  (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) → ∃ Δ : PowerSeriesFrobeniusLift Λ P, Δ.h = h'
def even_theta_integrality_condition_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (ζ : ℂ) => 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : Pad_200 p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → root_coordinate_condition_2 D 𝔱 x →
  (S.C D).GaloisLevelCompatibility (v.σ ^ f) x x u → ∃ δ, root_datum_compatible D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, Ari_100 p M → Eqv p M δ (pairing_condition_of_abs_det_le (u M))
def root_datum_power_lift : Prop := ∀ (D : IsHypersurfacePresentation) (r₀ : ℕ), 0 < r₀ → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : transform_compatible D.n (EventuallyRingHom p)) (f : ℕ),
  0 < f → root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 δ' → Lie.ProductFieldAutomorphism D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = skew_adjoint_of_hermitian_contraction p δ' → ∃ δ, root_datum_compatible D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (skew_adjoint_of_hermitian_contraction p δ).map (· q) = (g ^ c).map (· q)
end finite_scale_index.RankedValueSpace
