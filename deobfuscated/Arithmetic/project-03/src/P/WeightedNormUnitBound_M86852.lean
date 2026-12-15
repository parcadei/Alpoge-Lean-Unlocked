import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

variable {σ A : Type} [CommRing A]

private theorem coeff_mul_weighted_components (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun binary_component hxy => ?_
  have hsum : weight w binary_component.1 + weight w binary_component.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff binary_component.1 = 0
  · simp [hx]
  by_cases hy : G.coeff binary_component.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w binary_component.1 = m by linarith, show weight w binary_component.2 = n by linarith]

private theorem weighted_norm_unit_bound [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, stable_subspace_of_commuting_span⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, h_arg_5452⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_mul_weighted_components w F G _ _ stable_subspace_of_commuting_span h_arg_5452 c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (stable_subspace_of_commuting_span a ha) (h_arg_5452 b hb)

private theorem weight_neg (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem polynomial_degree_condition_holds_3 : mul_support_weight_bracketing := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨weighted_norm_unit_bound w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := weighted_norm_unit_bound (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [weight_neg] at hle
  linarith

end w_arith.MultivariatePolynomialCoefficients
