import P.TrivialPolynomialReduction_M00775
import P.DisjointAverageNormDistBounds_M58801
import P.BoxParametrizationBot_M08473
import P.TruncateEqIffCoeffEq_M14500
import P.ExistsUniformTraceBound_M44118

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

namespace PolynomialRoots

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def fiber_translation_equiv : Pol_101 K dep →ₐ[K] MvPolynomial (RelationTerm dep) (Pol_101 K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem constant_coeff_fiber_translation (F : Pol_101 K dep) : (fiber_translation_equiv F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [fiber_translation_equiv]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [fiber_translation_equiv]

theorem translation_eq_fiber_of_level_zero {G : Pol_101 K dep} (hG : G ∈ supported K {v : RelationTerm dep | v.1.2 = 0}) :
    eventually_distance_bound_of_rationality p dep K G = fiber_translation_equiv G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : RelationTerm dep | v.1.2 = 0} → RelationTerm dep)).range by
        rwa [← supported_eq_range_rename])
  suffices e : (eventually_distance_bound_of_rationality p dep K).comp (rename Subtype.val) = fiber_translation_equiv.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, wed_100⟩ := v
  have hv' : v.1.2 = 0 := wed_100
  have hu := MultivariatePolynomialTheory.support_polynomial_top_coeff (p := p) (K := K) v
  have hu' := MultivariatePolynomialTheory.support_polynomial_top_coeff (p := p) (K := Pol_101 K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, MultivariatePolynomialTheory.witt_sum_coeff, hv',
      WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', fiber_translation_equiv, aeval_X]

omit [Fact p.Prime] in
theorem translated_monomial_triangular (β : Mat_100 dep) :
    (∀ j, (fiber_translation_equiv (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧
        (fiber_translation_equiv (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : Mat_100 dep) (a : RelationTerm dep),
      ((∀ j, (fiber_translation_equiv (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧
          (fiber_translation_equiv (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (fiber_translation_equiv (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (fiber_translation_equiv (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (fiber_translation_equiv (monomial (γ + single a 1) (1 : K))).coeff j =
        (fiber_translation_equiv (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (fiber_translation_equiv (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, fiber_translation_equiv, aeval_X, ← fiber_translation_equiv, mul_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (fiber_translation_equiv (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem coeff_mul_of_divisible_support {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β =
        P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk eva_108
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) eva_108
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero wed_100) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem prime_power_dvd_support_exponent [CharP K p] (i : ℕ) (b : Mat_100 dep) (c : K) {k : Mat_100 dep}
    (hk : k ∈ (fiber_translation_equiv (monomial (MultivariatePolynomialCoefficients.up id (fun _ => p ^ i) b) c)).support)
    (v : RelationTerm dep) :
    p ^ i ∣ k v := by
  let φK : Pol_101 K dep →ₐ[K] Pol_101 K dep := aeval fun v => X v ^ p ^ i
  let h_loc_14883 : MvPolynomial (RelationTerm dep) (Pol_101 K dep) →ₐ[Pol_101 K dep] MvPolynomial (RelationTerm dep) (Pol_101 K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : Pol_101 K dep →ₐ[K] MvPolynomial (RelationTerm dep) (Pol_101 K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (MultivariatePolynomialCoefficients.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (MultivariatePolynomialCoefficients.map_monomial_of_map_variable_pow (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : fiber_translation_equiv.comp φK = (h_loc_14883.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, h_loc_14883, χ, aeval_X, map_pow,
        fiber_translation_equiv, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution (f := id) (e := fun _ => p ^ i) (φ := h_loc_14883)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, MultivariatePolynomialCoefficients.transported_chart_apply Function.injective_id]
  exact dvd_mul_right _ _

def scale_adjoint_span (q : ℕ) (a : Mat_100 dep) : Mat_100 dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem scale_adjoint_span_le (q : ℕ) (a : Mat_100 dep) : scale_adjoint_span q a ≤ a := fun v => by
  simp only [scale_adjoint_span, mapRange_apply]
  exact Nat.mod_le _ _

theorem scaled_monomial_coefficient_formula [Finite ι] [CharP K p] {m : ℕ} {β : Mat_100 dep} (hβ : ∀ v, β v < p ^ m)
    (a : Mat_100 dep) (c : K) :
    (fiber_translation_equiv (monomial a c)).coeff β =
      (fiber_translation_equiv (monomial (scale_adjoint_span (p ^ m) a) (1 : K))).coeff β * monomial
          (a - scale_adjoint_span (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := MultivariatePolynomialCoefficients.exists_scaled_weights_with_log_bound (f := id) (e := fun _ => p ^ m)
      (b := a - scale_adjoint_span (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, scale_adjoint_span, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (scale_adjoint_span (p ^ m) a) (1 : K) * monomial
      (a - scale_adjoint_span (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (scale_adjoint_span_le _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff_mul_of_divisible_support hβ _ _ fun k hk v =>
      prime_power_dvd_support_exponent m b c hk v,
    constant_coeff_fiber_translation]

end PolynomialRoots

open PolynomialRoots in
theorem specialize_to_univariate_1 : polynomial_elimination_condition_51 := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have tan_101 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hei_109 : ∀ a ∈ G.support, ∀ w : RelationTerm (exponent_vector r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs
        (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, h_loc_5999, h_arg_8034⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (scale_adjoint_span (p ^ m)))
  obtain ⟨a₀, ha₀, h_le_2800⟩ := Finset.mem_image.1 h_loc_5999
  have h_lt_1211 : ∀ v, β v < p ^ m := fun v => by
    rw [← h_le_2800]
    simp only [scale_adjoint_span, mapRange_apply]
    exact Nat.mod_lt _ tan_101
  have h_loc_1360 : ∀ {a}, scale_adjoint_span (p ^ m) a = β → β ≤ a := fun h => h ▸ scale_adjoint_span_le _ _
  set H := ∑ a ∈ G.support.filter (fun a => scale_adjoint_span (p ^ m) a = β),
      monomial (a - β) (G.coeff a) with h_arg_11003
  have hD : D p K β G = H := by
    rw [derivation_eq_sum_pderiv_1, translation_eq_fiber_of_level_zero hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, h_arg_11003, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [scaled_monomial_coefficient_formula h_lt_1211]
    split_ifs with h
    · rw [h, (translated_monomial_triangular β).2, one_mul]
    · rw [by_contra fun h' => h ((h_arg_8034 (Finset.mem_image_of_mem _ ha)
          ((translated_monomial_triangular _).1 β h')).antisymm
        ((translated_monomial_triangular _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, scale_adjoint_span (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have h_ne_zero_173 : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [h_arg_11003, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha eva_108
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => eva_108 ?_)
        rw [← tsub_add_cancel_of_le (h_loc_1360 (Finset.mem_filter.1 ha).2), he,
            tsub_add_cancel_of_le (h_loc_1360 h_le_2800)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, h_le_2800⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ exponent_vector r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have h_loc_16210 : ∀ l, disjoint_average_norm_dist_bounds p (exponent_vector r (m + 1)) K (X l) =
      X (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l) ^ (fun l => p ^ (exponent_vector r (m + 1) l - 1)) l := fun l => by
    rw [disjoint_average_norm_dist_bounds, aeval_X, ← MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (MultivariatePolynomialCoefficients.box_parametrization_bot h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := MultivariatePolynomialCoefficients.exists_preimage_of_support_lift h_loc_16210 (R := H) fun b hb => by
    obtain ⟨a, ha, parabolic_automorphism_of_scale, rfl⟩ := hHs b hb
    refine MultivariatePolynomialCoefficients.exists_scaled_weights_with_log_bound (fun l l' hl =>
        congrArg (fun w : RelationTerm (exponent_vector r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, hei_109 a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← parabolic_automorphism_of_scale]
      simp only [exponent_vector, Nat.add_sub_cancel, scale_adjoint_span, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have exists_weighted_homogeneous_monic_relation : ∀ b ∈ H.support, finrank_adjoin_le_card_of_galois_labels p 1 b = γ - finrank_adjoin_le_card_of_galois_labels p 1 β := fun b hb => by
    obtain ⟨a, ha, parabolic_automorphism_of_scale, rfl⟩ := hHs b hb
    have e : finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 (a - β) + finrank_adjoin_le_card_of_galois_labels p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (h_loc_1360 parabolic_automorphism_of_scale)]
      exact map_add _ _ _
    have := mem_weighted_polynomial_subspace_iff.1 hγ a ha
    linarith
  have h_mem_1818 : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - finrank_adjoin_le_card_of_galois_labels p 1 β :=
      fun a ha => by
    rw [← MultivariatePolynomialCoefficients.scaled_weight_eq_degree (p := p) h0]
    exact exists_weighted_homogeneous_monic_relation _ (hsupp a ha)
  have eva_108 : h ≠ 0 := by
    rintro rfl
    exact h_ne_zero_173 (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 eva_108
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, eva_108, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have h_mem_1165 : ∀ v ∈ β.support, v.1.2 = 0 := fun v wed_100 => by_contra fun h =>
      Finsupp.mem_support_iff.1 wed_100 (Nat.eq_zero_of_le_zero
          ((h_loc_1360 h_le_2800 v).trans (hei_109 a₀ ha₀ v h).le))
    have h_loc_5629 : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * exists_monic_division_degree_bound p v) ≤ 1 := fun v wed_100 => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (h_lt_1211 v).le
      simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, h_mem_1165 v wed_100, zero_add, pow_one, exponent_vector]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v wed_100 v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [h_mem_1165 v (Finset.mem_coe.1 wed_100), h_mem_1165 v' (Finset.mem_coe.1 hv')]
    calc finrank_adjoin_le_card_of_galois_labels p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * exists_monic_division_degree_bound p v) := by
          rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum h_loc_5629
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (h_mem_1818 b (MvPolynomial.mem_support_iff.2 hb)).trans (h_mem_1818 a₁ ha₁).symm
  · rw [h_mem_1818 a₁ ha₁]
    linarith [MultivariatePolynomialCoefficients.unit_weight_nonneg (p := p) β]

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private def univariate_relation_term (m : ℕ) : RelationTerm (exponent_vector 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem relation_term_eq_base_of_level_zero {m : ℕ} {v : RelationTerm (exponent_vector 1 (m + 1))} (h : v.1.2 = 0) : v = univariate_relation_term m := by
  obtain ⟨⟨l, j⟩, wed_100⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem coeff_single_eq_univariate_coeff {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (univariate_relation_term m) : Pol_101 K (exponent_vector 1 (m + 1))) g).coeff (single (univariate_relation_term m) k) =
        g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg,
        Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem single_weight_eq_div_prime_pow (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (single (univariate_relation_term m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, weight_single, exists_monic_division_degree_bound, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [univariate_relation_term, exponent_vector, zero_add, pow_succ]
  field_simp

theorem prime_field_polynomial_estimate : polynomial_elimination_condition_4 := by
  intro p _ K _ _ m B θ R hB hθ hR exists_weighted_homogeneous_monic_relation hind
  set v0 := univariate_relation_term m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with h_arg_849
  have h_loc_22674 : Polynomial.aeval (X v0 : Pol_101 K (exponent_vector 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : Pol_101 K (exponent_vector 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) :
          Pol_101 K (exponent_vector 1 (m + 1)) →ₐ[K] Pol_101 K (exponent_vector 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [h_arg_849] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [relation_term_eq_base_of_level_zero hi']
      simp [v0]
  by_contra eva_108
  have hf : f ≠ 0 := fun h => eva_108 (by rw [← h_loc_22674, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have h_loc_1160 : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← h_loc_22674, coeff_single_eq_univariate_coeff]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 exists_weighted_homogeneous_monic_relation) hmem
    rw [Set.mem_ofPred_eq, single_weight_eq_div_prime_pow, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with h_arg_13750
  have hk : (p : ℝ) ^ m * θ < k := by rw [h_arg_13750, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ =>
        ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [weight_filtration_submodule, Submodule.mem_comap] at hi
    have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : Pol_101 K (exponent_vector 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← h_loc_22674, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (integer_witt_lift p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [integer_witt_lift]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [trdeg_of_independent_coordinate_polynomials, ev, aeval_X]
      change ((WittCoordinateLift.map (C : K →+* Pol_101 K (exponent_vector 1 (m + 1))) (integer_witt_lift p K fun _ => ((i : ℕ) : ℤ)) +
        exists_universal_support_polynomial p (exponent_vector 1 (m + 1)) K : WittCoordinateLift p (Fin 1) (Pol_101 K (exponent_vector 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, WittCoordinateLift.map, WittVector.map_coeff, hc,
          Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, trace_bound_of_entry_bounds] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have h_loc_2456 : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : Pol_101 K (exponent_vector 1 (m + 1)))
              (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, coeff_single_eq_univariate_coeff]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, single_weight_eq_div_prime_pow, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ h_loc_2456).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have height_bound_prod : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C
        (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd height_bound_prod hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have h_le_845 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end w_arith.MultivariatePolynomialCoefficients

end

end
