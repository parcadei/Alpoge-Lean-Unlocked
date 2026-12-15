import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ExistsBoundedCounterexampleCondition_M04601
import P.ValueDirectSumGeLogCard_M72776
import P.IsIntegralOfPrimeLocalTests_M05561

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
variable {n l p c : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' : transform_compatible n A}

theorem is_unit_factorial_of_lt_prime_1 (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem is_unit_factorial_of_le_1 {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem is_unit_factorial_map (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem projective_chart_valuation_estimate (u : IsUnit (c.factorial : A)) : growth_subalgebra.AffineRelationSystem c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem exists_section_derivative_matrix (P : comm_ring_condition p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem transform_top_iff_automorphism : valuation_transform_condition H ⊤ g ↔ ProductFieldAutomorphism H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem product_field_automorphism_map (a : ProductFieldAutomorphism H.L g) (f : A →+* B) : ProductFieldAutomorphism H.L (g.map f) := (map_aeval_matrix (transform_top_iff_automorphism.2 a) f).1
theorem commutes_with_projection {S} : g ∈ HomogeneousMonomialCircuit H A S ↔ GermExpressionBound H S g := forall₂_congr fun _ _ => not_imp_comm
theorem mem_orthogonal_top_iff {v} : v ∈ growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem inv_mem_and_mul_inv (γ : growth_subalgebra.PairedRepresentationBounds H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.exists_right_inverse_mem h; inv_eq_right_inv e ▸ a
theorem valuation_transform_of_mem_group (γ : growth_subalgebra.PairedRepresentationBounds H A) (h : g ∈ G H Λ ⊤) : valuation_transform_condition H Λ g := ⟨γ.product_automorphism_of_fixed_vectors h, commutes_with_projection.1 (γ.generated_le_weight_submonoid h).2⟩

structure CoordinateComplexityBounds (H : WeightedLieBasis n l) (c : ℕ) : Prop where
  exists_factorial_unit_threshold_of_std : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → SeparatedWeightHypotheses H R ∧ growth_subalgebra.binary_lie_comparison_property.SeparatedWeightBounds H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : transform_compatible n R, ProductFieldAutomorphism H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem exists_integral_regular_representation (h : growth_subalgebra.zilber_pink_height_bound_13) (σ : growth_subalgebra.Std H) : ∃ c, 0 < c ∧ CoordinateComplexityBounds H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, exists_factorial_unit_threshold_of_std⟩ := σ.exists_factorial_unit_threshold_of_std
  refine ⟨c + c', by omega, exists_factorial_unit_threshold_of_std _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (exists_factorial_unit_threshold_of_std _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := is_unit_factorial_of_le_1 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (projective_chart_valuation_estimate v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (projective_chart_valuation_estimate v) 1).1 (one_action_witt_lift (Λ := ⊤)).1
  rw [growth_subalgebra.canonical_order_change_frame γ.two] at hk hk₁
  have t : ∀ {δ : transform_compatible n ℤ} {g k : transform_compatible n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (projective_chart_valuation_estimate (is_unit_factorial_map v f)) _).1 (product_field_automorphism_map a f)).unique
    ⟨d, _, growth_subalgebra.canonical_order_change_frame (γ.map f).two ▸ growth_subalgebra.map_matrix_mem_top f γ.two hk, t e⟩
    ⟨d₁, _, growth_subalgebra.canonical_order_change_frame (γ.map f).two ▸ mul_mem (growth_subalgebra.map_matrix_mem_top f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toPairedRepresentationBounds.exists_right_inverse_mem hk₁
  have : g = k' * k := smul_cancel_of_regular v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem CoordinateComplexityBounds.mono (κ : CoordinateComplexityBounds H c) {c' : ℕ} (h : c ≤ c') : CoordinateComplexityBounds H c' :=
  ⟨fun R _ u => κ.exists_factorial_unit_threshold_of_std R (is_unit_factorial_of_le_1 h u), fun R _ _ u => κ.loc R (is_unit_factorial_of_le_1 h u)⟩
theorem norm_kronecker_eq_mul [IsLocalRing A] (γ : SeparatedWeightHypotheses H A) (δ : growth_subalgebra.binary_lie_comparison_property.SeparatedWeightBounds H A) (h : g ∈ G H ⊤ ⊤) (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) :
    g ∈ G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) ⊤ := by
  have s := commutes_with_projection.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.root_coroot_comap_bound δ h (growth_subalgebra.is_unit_lead_of_mul_eq_one (ν := μ) (mul_nonsing_inv _ (analytic_at_det_of_entries a))
    (.inr (growth_subalgebra.mem_opposite_coefficient_loci (growth_subalgebra.directional_difference_le_succ s fun v z => (mem_orthogonal_top_iff.1 z).ge)).2))
  obtain ⟨v, wed_100, -, e'⟩ := γ.toPairedRepresentationBounds.exists_right_inverse hu
  have cont_diff_at_smul_fderiv_apply := (γ.toPairedRepresentationBounds.generated_le_weight_submonoid hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (growth_subalgebra.eq_zero_of_disjoint_supports (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s cont_diff_at_smul_fderiv_apply) (this ▸ sub_mem
    (growth_subalgebra.mul_mem_homogeneous_circuit cont_diff_at_smul_fderiv_apply (γ.toPairedRepresentationBounds.padic_subfield_iff_matrix_identities.1 hu').2 fun x a y b => ?_) (growth_subalgebra.mul_mem_homogeneous_circuit (γ.toPairedRepresentationBounds.padic_subfield_iff_matrix_identities.1 wed_100).2 s fun x a y b => ?_))
    fun v a b => b (mem_orthogonal_top_iff.1 a))]
  · exact hm
  · have := mem_orthogonal_top_iff.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := mem_orthogonal_top_iff.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem CoordinateComplexityBounds.prime_quotient_substitution_relations [IsDomain A] (κ : CoordinateComplexityBounds H c) (u : IsUnit (c.factorial : A)) (a : ProductFieldAutomorphism H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := is_unit_factorial_map u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (product_field_automorphism_map a _) K _, growth_subalgebra.map_matrix_mem_top _ (κ.exists_factorial_unit_threshold_of_std R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem CoordinateComplexityBounds.linear_dependence_of_minpoly_degree_bound (κ : CoordinateComplexityBounds H c) (u : IsUnit (c.factorial : A)) (a : ProductFieldAutomorphism H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.prime_quotient_substitution_relations (is_unit_factorial_map u (Ideal.Quotient.mk Q)) (product_field_automorphism_map a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.prime_quotient_substitution_relations (is_unit_factorial_map u (Ideal.Quotient.mk Q)) (product_field_automorphism_map a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem exi_102 (h : growth_subalgebra.zilber_pink_height_bound_13) : growth_group_specialization_invariance := fun _ _ _ σ => let ⟨c, c0, κ⟩ := exists_integral_regular_representation h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.prime_quotient_substitution_relations (is_unit_factorial_of_lt_prime_1 hp hc j) a f').2 ((κ.prime_quotient_substitution_relations (is_unit_factorial_of_lt_prime_1 hp hc j) a f).1 hf)⟩⟩

end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
