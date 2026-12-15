import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1


namespace absolute_value_bound_of_valuations
section IntegralMatrixHypotheses
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def exists_primitive_element_of_finite_family (c : K) (hc : regular_at_laurent_place j c) : regular_away_from_pole_algebra j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma regular_at_laurent_place_add {a b : K} (ha : regular_at_laurent_place j a) (hb : regular_at_laurent_place j b) : regular_at_laurent_place j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma regular_at_laurent_place_mul {a b : K} (ha : regular_at_laurent_place j a) (hb : regular_at_laurent_place j b) : regular_at_laurent_place j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma regular_at_laurent_place_algebra_map (a : k) : regular_at_laurent_place j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma regular_at_laurent_place_one : regular_at_laurent_place j 1 := by simpa using regular_at_laurent_place_algebra_map j (1 : k)

lemma regular_at_laurent_place_neg {a : K} (ha : regular_at_laurent_place j a) : regular_at_laurent_place j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma primitive_element_mul {a b : K} (ha : regular_at_laurent_place j a) (hb : regular_at_laurent_place j b) :
    exists_primitive_element_of_finite_family j (a * b) (regular_at_laurent_place_mul j ha hb) = exists_primitive_element_of_finite_family j a ha * exists_primitive_element_of_finite_family j b hb := Subtype.ext (map_mul j a b)

lemma laurent_lift_add {a b : K} (ha : regular_at_laurent_place j a) (hb : regular_at_laurent_place j b) :
    exists_primitive_element_of_finite_family j (a + b) (regular_at_laurent_place_add j ha hb) = exists_primitive_element_of_finite_family j a ha + exists_primitive_element_of_finite_family j b hb := Subtype.ext (map_add j a b)

lemma regular_algebra_map_constant (a : k) : exists_primitive_element_of_finite_family j (algebraMap k K a) (regular_at_laurent_place_algebra_map j a) = algebraMap k (regular_away_from_pole_algebra j)
    a :=
  Subtype.ext (j.commutes a)

lemma primitive_element_congr {a b : K} (h : a = b) (ha : regular_at_laurent_place j a) (hb : regular_at_laurent_place j b) : exists_primitive_element_of_finite_family j a ha = exists_primitive_element_of_finite_family j b hb
    := by
  subst h; rfl

def Val (χ : regular_away_from_pole_algebra j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : regular_at_laurent_place j c) (hcf : regular_at_laurent_place j (c * f)), χ (exists_primitive_element_of_finite_family j c hc) ≠ 0 ∧
    χ (exists_primitive_element_of_finite_family j (c * f) hcf) = w * χ (exists_primitive_element_of_finite_family j c hc)

variable {j} {χ : regular_away_from_pole_algebra j →+* ℂ} {σ : k →+* ℂ}

lemma Val.plane_interpolation_bound {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', h_loc_22643, h_le_6229, hw'⟩ := h'
  have e1 := primitive_element_mul j hcf hc'
  have e2 := primitive_element_mul j h_loc_22643 hc
  have spe_100 : exists_primitive_element_of_finite_family j (c * f * c') (regular_at_laurent_place_mul j hcf hc') = exists_primitive_element_of_finite_family j (c' * f * c) (regular_at_laurent_place_mul j h_loc_22643 hc) :=
    primitive_element_congr j (by ring) _ _
  rw [e1, e2] at spe_100
  have finite_prime_condition_of_max_valuation_diff := congrArg χ spe_100
  rw [map_mul, map_mul, hw, hw'] at finite_prime_condition_of_max_valuation_diff
  have : (w - w') * (χ (exists_primitive_element_of_finite_family j c hc) * χ (exists_primitive_element_of_finite_family j c' hc')) = 0 := by linear_combination finite_prime_condition_of_max_valuation_diff
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 h_le_6229)

lemma Val.residue_condition_of_succ {f : K} (hf : regular_at_laurent_place j f) : Val j χ f (χ (exists_primitive_element_of_finite_family j f hf)) := by
  refine ⟨1, regular_at_laurent_place_one j, by simpa using hf, ?_, ?_⟩
  · rw [primitive_element_congr j (map_one (algebraMap k K)).symm (regular_at_laurent_place_one j) (regular_at_laurent_place_algebra_map j 1), regular_algebra_map_constant];
      simp
  · rw [primitive_element_congr j (map_one (algebraMap k K)).symm (regular_at_laurent_place_one j) (regular_at_laurent_place_algebra_map j 1), regular_algebra_map_constant]
    simp only [map_one, mul_one]; exact congrArg χ (primitive_element_congr j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_le_6229, wed_100⟩ := hg
  have h1 : regular_at_laurent_place j (c * c' * (f + g)) := by
    convert regular_at_laurent_place_add j (regular_at_laurent_place_mul j hcf hc') (regular_at_laurent_place_mul j hcg hc) using 1; ring
  refine ⟨c * c', regular_at_laurent_place_mul j hc hc', h1,
    by rw [primitive_element_mul j hc hc', map_mul]; exact mul_ne_zero hc0 h_le_6229, ?_⟩
  rw [primitive_element_congr j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (regular_at_laurent_place_add j (regular_at_laurent_place_mul j hcf hc') (regular_at_laurent_place_mul j hcg hc)), laurent_lift_add j (regular_at_laurent_place_mul j hcf hc')
        (regular_at_laurent_place_mul j hcg hc),
    primitive_element_mul j hcf hc', primitive_element_mul j hcg hc, primitive_element_mul j hc hc']
  simp only [map_add, map_mul, hw, wed_100]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_le_6229, wed_100⟩ := hg
  have h1 : regular_at_laurent_place j (c * c' * (f * g)) := by
    convert regular_at_laurent_place_mul j hcf hcg using 1; ring
  refine ⟨c * c', regular_at_laurent_place_mul j hc hc', h1,
    by rw [primitive_element_mul j hc hc', map_mul]; exact mul_ne_zero hc0 h_le_6229, ?_⟩
  rw [primitive_element_congr j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (regular_at_laurent_place_mul j hcf hcg),
      primitive_element_mul j hcf hcg,
    primitive_element_mul j hc hc']
  simp only [map_mul, hw, wed_100]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.residue_condition_of_succ (χ := χ) (regular_at_laurent_place_algebra_map j a)
  rwa [regular_algebra_map_constant, ← RingHom.comp_apply, hχ] at this

end IntegralMatrixHypotheses
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section h_arg_3271
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : regular_away_from_pole_algebra j →+* ℂ} {σ : k →+* ℂ}

lemma Val.tendsto_of_flat_valuation_transfer (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.exists_bounded_local_ideal_expansion (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.exi_106 (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.tendsto_of_flat_valuation_transfer hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.exi_104 {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : regular_at_laurent_place j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [primitive_element_congr j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.value_ne_zero_of_inverse (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.plane_interpolation_bound (Val.tendsto_of_flat_valuation_transfer hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.map_pow_and_aeval_of_map_mul_right (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.valuation_eval_bivariate (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.map_pow_and_aeval_of_map_mul_right hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end h_arg_3271
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma mem_valuation_subring_of_integral (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
    (hf : IsIntegral (Algebra.adjoin k {φ}) f) : f ∈ P := by
  let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := h1 }
  have hle : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  obtain ⟨p, hm, hp⟩ := hf
  let ι : Algebra.adjoin k {φ} →+* P :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' :=
        rfl,
      map_add' := fun _ _ => rfl }
  have : IsIntegral P f := ⟨p.map ι, hm.map ι, by rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := K)).1 this
  rw [← hy]; exact y.2

lemma regular_at_laurent_place_of_integral (hφ : regular_at_laurent_place j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    regular_at_laurent_place j f :=
  fun P h1 h2 => mem_valuation_subring_of_integral P h1 (hφ P h1 h2) hf

lemma integral_of_regular_at_laurent_place (h_loc_11950 : (j φ).order < 0) {f : K} (hf : regular_at_laurent_place j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, h_subset_63, h_ne_zero_128⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine h_ne_zero_128 (hf V (fun a => h_subset_63 ?_) ⟨φ, h_subset_63 ?_, h_loc_11950⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma exists_regular_denominator (hφ : regular_at_laurent_place j φ)
    (nonvanishing_on_closed_ball_of_frequently : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', regular_at_laurent_place j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, has_matrix_derivative_at_ratio, hint⟩ := nonvanishing_on_closed_ball_of_frequently c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => has_matrix_derivative_at_ratio (by simp [h]), _, regular_at_laurent_place_of_integral hφ hint, ?_⟩
  field_simp
  rfl

lemma finite_exceptional_specializations {σ : k →+* ℂ} (hφ : regular_at_laurent_place j φ)
    (weight_difference_bound : ∀ f : K, ∃ c, c ≠ 0 ∧ regular_at_laurent_place j c ∧ regular_at_laurent_place j (c * f))
    (height_ratio_le : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', regular_at_laurent_place j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : regular_away_from_pole_algebra j →+* ℂ, χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ →
      χ (exists_primitive_element_of_finite_family j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := weight_difference_bound f
  obtain ⟨P, hP, c', hc', hcc⟩ := height_ratio_le c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have h_loc_9373 : regular_at_laurent_place j (aeval φ P) := hcc ▸ regular_at_laurent_place_mul j hc hc'
  have e1 := (Val.residue_condition_of_succ (χ := χ) h_loc_9373).plane_interpolation_bound (Val.map_pow_and_aeval_of_map_mul_right hχ (Val.residue_condition_of_succ hφ) P)
  have e2 : χ (exists_primitive_element_of_finite_family j c hc) * χ (exists_primitive_element_of_finite_family j c' hc') = χ (exists_primitive_element_of_finite_family j (aeval φ P) h_loc_9373) := by
    rw [← map_mul, ← primitive_element_mul]; exact congrArg χ (primitive_element_congr j hcc _ _)
  have eva_108 : χ (exists_primitive_element_of_finite_family j (aeval φ P) h_loc_9373) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (exists_primitive_element_of_finite_family j (c * f) hcf) / χ (exists_primitive_element_of_finite_family j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact eva_108 e2.symm
  · have : χ (exists_primitive_element_of_finite_family j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact eva_108 e2.symm
    field_simp

end Int
end absolute_value_bound_of_valuations


namespace absolute_value_bound_of_valuations
section Chain
variable {k : Type} [Field k]

def has_deriv_at_linear_exp_action (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma coeff_derivation_eq_derivative_coeff (Q : k[X][X]) (i : ℕ) : (has_deriv_at_linear_exp_action Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [has_deriv_at_linear_exp_action, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma coeff_derivative_add_1 (p q : k[X][X]) : has_deriv_at_linear_exp_action (p + q) = has_deriv_at_linear_exp_action p + has_deriv_at_linear_exp_action q := by ext1 i; simp [coeff_derivation_eq_derivative_coeff]

lemma coeff_derivative_monomial_5 (n : ℕ) (a : k[X]) : has_deriv_at_linear_exp_action (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [coeff_derivation_eq_derivative_coeff, coeff_monomial]; split_ifs <;> simp

lemma value_direct_sum_ge_log_card (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (has_deriv_at_linear_exp_action Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, coeff_derivative_add_1, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, coeff_derivative_monomial_5, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, smul_eq_mul, map_mul,
      map_natCast, nsmul_eq_mul]
    ring

lemma map_eval₂ {L : Type} [CommRing L] [Algebra k L] {K : Type} [Field K] [Algebra k K] (j : K
    →ₐ[k] L) (x φ : K) (Q : k[X][X]) :
    j (Q.eval₂ (aeval x).toRingHom φ) = Q.eval₂ (aeval (j x)).toRingHom (j φ) := by
  have h : (j : K →+* L).comp (aeval x).toRingHom = (aeval (j x)).toRingHom :=
    RingHom.ext fun p : k[X] => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (aeval_algHom_apply j x p).symm
  calc j (Q.eval₂ (aeval x).toRingHom φ) = (j : K →+* L) (Q.eval₂ (aeval x).toRingHom φ) := rfl
    _ = Q.eval₂ ((j : K →+* L).comp (aeval x).toRingHom) (j φ) := hom_eval₂ _ _ _ _
    _ = _ := by rw [h]

end Chain

section Rel
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev exists_partial_specialization_lift (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma exists_bivariate_relation_of_dim_le_one (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ exists_partial_specialization_lift x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, mul_vec_mem_kernel⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (g i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : K)).1 (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  let c : Fin (d + 1) → k[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l
  let Q : k[X][X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hS : ∏ l, aeval x (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hc : ∀ i, aeval x (c i) = (g i : K) * ∏ l, aeval x (s l) := by
    intro i
    simp only [c, map_mul, map_prod, hrs i, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x
        (s l))
      (Finset.mem_univ i)]
    field_simp [hs i]
  have hcoeff : Q.coeff i0 = c i0 := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp), if_pos
        rfl]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · have : aeval x (c i0) = 0 := by rw [← hcoeff, h0, coeff_zero, map_zero]
    rw [hc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact mul_vec_mem_kernel (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [exists_partial_specialization_lift, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma exists_simple_specialized_root [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ exists_partial_specialization_lift x ψ Q = 0 ∧
      exists_partial_specialization_lift x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ exists_partial_specialization_lift x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := exists_bivariate_relation_of_dim_le_one (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, exists_weighted_homogeneous_monic_relation, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', h_le_2070, lie_bracket_eq_zero_of_ne⟩ := exists_bivariate_relation_of_dim_le_one (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [exists_weighted_homogeneous_monic_relation]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, lie_bracket_eq_zero_of_ne⟩).trans h_le_2070
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [exists_partial_specialization_lift, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [exists_weighted_homogeneous_monic_relation] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section Deriv
variable {k : Type} [Field k]

lemma derivative_const_add_var : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma eval_of_nested_relation [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
    ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by intro e; rw [e, HahnSeries.order_zero] at h; exact lt_irrefl _ h
  have hc : f.coeff f.order ≠ 0 := fun e => hf (HahnSeries.coeff_order_eq_zero.1 e)
  have := congrArg (fun g : k⸨X⸩ => g.coeff (f.order - 1)) h0
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (Int.cast_eq_zero.1 h1) (ne_of_lt h)
  · exact hc h1

variable {K : Type} [Field K] [Algebra k K]

lemma laurent_parameter_polynomial_relation [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (h_loc_13677 : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : exists_partial_specialization_lift x φ Φ = 0) (hT : exists_partial_specialization_lift x φ (derivative Φ) ≠ 0) :
    exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ) ≠ 0 ∧ j (-(exists_partial_specialization_lift x φ (derivative Φ)) / exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ)) * D (j φ) = 1 := by
  have hc := value_direct_sum_ge_log_card D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [exists_partial_specialization_lift] at h0 hT
  rw [h0, map_zero, map_zero, h_loc_13677, map_add, D.map_algebraMap, zero_add, hD, derivative_const_add_var,
      mul_one] at hc
  have h_loc_5542 : D (j φ) ≠ 0 := by rw [hD]; exact eval_of_nested_relation _ hφ
  have h_loc_10535 : j (exists_partial_specialization_lift x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ) ≠ 0 := by
    intro e
    simp only [exists_partial_specialization_lift] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero h_loc_10535 h_loc_5542 hc.symm
  refine ⟨hdx, ?_⟩
  have h_ne_zero_252 : j (exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [exists_partial_specialization_lift] at h_ne_zero_252 h_loc_10535 ⊢
  field_simp
  linear_combination hc

end Deriv
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section Count
open scoped ENNReal

lemma count_1 {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (scaled_root_bound : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact scaled_root_bound i⟩
  have he : Function.Injective e := by
    intro i i' hii'
    exact hinj i i' (congrArg Sigma.fst hii')
      (congrArg (fun p : Σ s : S, (q s).roots.toFinset => (p.2 : ℂ)) hii')
  calc ∑' i, F i ≤ ∑' i, h (pr i) := ENNReal.tsum_le_tsum hF
    _ = ∑' i, (fun p : Σ s : S, (q s).roots.toFinset => h p.1) (e i) := rfl
    _ ≤ ∑' p : Σ s : S, (q s).roots.toFinset, h p.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective he (fun p => h p.1)
    _ = ∑' s, ∑' _ : (q s).roots.toFinset, h s := ENNReal.tsum_sigma' _
    _ ≤ ∑' s, (d : ℝ≥0∞) * h s := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_coe]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq s).2)
    _ = d * ∑' s, h s := ENNReal.tsum_mul_left

lemma exists_valuation_representative_1 (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = exists_partial_specialization_lift x α Q := by
  have hint : IsIntegral k⟮x⟯ α := .of_finite _ _
  have hg : g ∈ Algebra.adjoin k⟮x⟯ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (P.coeff i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (P.coeff i : K)).1 (P.coeff
        i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  set N := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range N, monomial i (r i * ∏ l ∈ (Finset.range N).erase i, s l),
    ∏ l ∈ Finset.range N, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hs l,
        ?_⟩
  have h1 : (aeval α P : K) = ∑ i ∈ Finset.range N, (P.coeff i : K) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, N]
  simp only [AlgHom.toRingHom_eq_coe, exists_partial_specialization_lift, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section WeightlessPointMass
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.pol_100 {χ : regular_away_from_pole_algebra j →+* ℂ} (hχ : χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.exists_bounded_local_ideal_expansion hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma exists_finite_bihomogeneous_relations (hφ : regular_at_laurent_place j φ) (h_loc_11950 : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, regular_at_laurent_place j (gen l)) ∧
      ∀ f, regular_at_laurent_place j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => regular_at_laurent_place_of_integral hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, integral_of_regular_at_laurent_place h_loc_11950 hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
      Submodule.span (Algebra.adjoin k {φ}) (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have hc' : ∀ l, ∃ P : k[X], ((c l : Algebra.adjoin k {φ}) : K) = aeval φ P := by
    intro l
    have : ((c l : Algebra.adjoin k {φ}) : K) ∈ (aeval (R := k) φ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (c l).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  choose P hP using hc'
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP l, Algebra.smul_def]
  rfl

lemma regular_character_ext (hφ : regular_at_laurent_place j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, regular_at_laurent_place j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ regular_away_from_pole_algebra j ↔ ∃ f, regular_at_laurent_place j f ∧ j f = y)
    {χ₁ χ₂ : regular_away_from_pole_algebra j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ) (hT : χ₁ (exists_primitive_element_of_finite_family j φ hφ) = χ₂ (exists_primitive_element_of_finite_family j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : regular_away_from_pole_algebra j →+* ℂ, χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (exists_primitive_element_of_finite_family j f hf) = ∑ l, ((P l).map σ).eval (χ (exists_primitive_element_of_finite_family j φ hφ)) * v l := by
    intro χ hχ wed_100
    have h := Val.pol_100 hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.map_pow_and_aeval_of_map_mul_right hχ (Val.residue_condition_of_succ hφ) (P l)).mul (wed_100 l))
    rw [← hPf] at h
    exact (Val.residue_condition_of_succ hf).plane_interpolation_bound h
  show χ₁ (exists_primitive_element_of_finite_family j f hf) = χ₂ (exists_primitive_element_of_finite_family j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end WeightlessPointMass
end absolute_value_bound_of_valuations

namespace absolute_value_bound_of_valuations
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma eval_eval_eq_map_eval_2 (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def Num_100 (φ : K) (hφ : regular_at_laurent_place j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : regular_away_from_pole_algebra j →+* ℂ, χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ → χ (exists_primitive_element_of_finite_family j φ hφ) = T → ∃ w,
      Val j χ g w

lemma exists_power_sum_representation (x y φ c f α : K) (hφ : regular_at_laurent_place j φ) (hc : regular_at_laurent_place j c) (hcf : regular_at_laurent_place j (c * f))
    (G p : k[X]) (Φ h_arg_10535 : k[X][X]) (i0 padic_field_derivation : ℕ) {n : ℕ} (gen : Fin n → K) (h_loc_19614 : Fin n → k[X][X])
    (TorsionUniformization_1 : Fin n → k[X]) (h_loc_24887 : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (adj_101 : exists_partial_specialization_lift x φ (derivative Φ) ≠ 0)
    (h_le_8703 : exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(exists_partial_specialization_lift x φ (derivative Φ)) / exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ)))
    (hΦ : exists_partial_specialization_lift x φ Φ = 0) (h_loc_7882 : exists_partial_specialization_lift x α h_arg_10535 = 0) (h_loc_7783 : h_arg_10535.natDegree ≤ padic_field_derivation)
    (mul_vec_mem_kernel : aeval x (h_arg_10535.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (TorsionUniformization_1 l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (TorsionUniformization_1 l) = exists_partial_specialization_lift x α (h_loc_19614 l))
    (hgen : ∀ f, regular_at_laurent_place j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (h_loc_20591 : ∀ l, regular_at_laurent_place
        j (gen l))
    (hPL : ∀ y, y ∈ regular_away_from_pole_algebra j ↔ ∃ f, regular_at_laurent_place j f ∧ j f = y) (T : ℂ)
    (exists_uniform_factorial_threshold : Num_100 j σ φ hφ T x) (gy : Num_100 j σ φ hφ T y) (h_arg_7068 : Num_100 j σ φ hφ T y⁻¹)
    (coordinate_valuation_data : Num_100 j σ φ hφ T (exists_partial_specialization_lift x φ (derivative Φ))⁻¹) (exists_aut_filtered_model_lift : Num_100 j σ φ hφ T (exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ))⁻¹)
    (gc : Num_100 j σ φ hφ T c⁻¹) (h_arg_13466 : Num_100 j σ φ hφ T α) (inv_height_bound_iff_mul_mem : Num_100 j σ φ hφ T (aeval x (h_arg_10535.coeff
        i0))⁻¹)
    (chart_repr_eventually_eq_comp : ∀ l, Num_100 j σ φ hφ T (aeval x (TorsionUniformization_1 l))⁻¹) :
    ∑' χ : {χ : regular_away_from_pole_algebra j →+* ℂ // χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧ χ (exists_primitive_element_of_finite_family j φ hφ) =
        T},
      ‖χ.1 (exists_primitive_element_of_finite_family j (c * f) hcf) / χ.1 (exists_primitive_element_of_finite_family j c hc)‖ₑ ^ (2 : ℝ) ≤
    padic_field_derivation * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((has_deriv_at_linear_exp_action Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : regular_away_from_pole_algebra j →+* ℂ // χ.comp (algebraMap k (regular_away_from_pole_algebra j)) = σ ∧ χ (exists_primitive_element_of_finite_family j φ hφ) = T}
  choose valuation_subring_coordinate_criterion hz using fun χ : ι => exists_uniform_factorial_threshold χ.1 χ.2.1 χ.2.2
  choose coordinate_exponent_2 hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose h_arg_3349 h_arg_8051 using fun χ : ι => h_arg_7068 χ.1 χ.2.1 χ.2.2
  choose h_loc_22979 h_mem_1890 using fun χ : ι => coordinate_valuation_data χ.1 χ.2.1 χ.2.2
  choose h_arg_3799 h_arg_535 using fun χ : ι => exists_aut_filtered_model_lift χ.1 χ.2.1 χ.2.2
  choose exists_bounded_analytic_order hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα h_loc_11880 using fun χ : ι => h_arg_13466 χ.1 χ.2.1 χ.2.2
  choose exists_homogeneous_auxiliary_family hwq using fun χ : ι => inv_height_bound_iff_mul_mem χ.1 χ.2.1 χ.2.2
  choose h_loc_20493 hwB using fun (χ : ι) l => chart_repr_eventually_eq_comp l χ.1 χ.2.1 χ.2.2
  have h_ne_zero_883 : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.residue_condition_of_succ (χ := χ.1) hφ; rwa [χ.2.2] at this
  have h_loc_665 : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (valuation_subring_coordinate_criterion χ) T = 0 := fun χ => by
    have h := Val.valuation_eval_bivariate χ.2.1 (hz χ) (h_ne_zero_883 χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.plane_interpolation_bound (Val.exists_bounded_local_ideal_expansion χ.2.1)
  have h_loc_6865 : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (valuation_subring_coordinate_criterion χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.value_ne_zero_of_inverse χ.2.1 adj_101 (Val.valuation_eval_bivariate χ.2.1 (hz χ) (h_ne_zero_883 χ) _) (h_mem_1890 χ)
  have h_loc_16655 : ∀ χ : ι, ((has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval (valuation_subring_coordinate_criterion χ) T ≠ 0 := fun χ =>
    Val.value_ne_zero_of_inverse χ.2.1 h_le_8703 (Val.valuation_eval_bivariate χ.2.1 (hz χ) (h_ne_zero_883 χ) _) (h_arg_535 χ)
  have hw0 : ∀ χ : ι, coordinate_exponent_2 χ ≠ 0 := fun χ => Val.value_ne_zero_of_inverse χ.2.1 hy0 (hwy χ) (h_arg_8051 χ)
  have hwG : ∀ χ : ι, coordinate_exponent_2 χ ^ 2 = (G.map σ).eval (valuation_subring_coordinate_criterion χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [h_loc_24887] at h
    exact h.plane_interpolation_bound (Val.map_pow_and_aeval_of_map_mul_right χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (valuation_subring_coordinate_criterion χ) / coordinate_exponent_2 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (valuation_subring_coordinate_criterion χ) T) /
        ((has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval (valuation_subring_coordinate_criterion χ) T)) := fun χ => by
    have h1 := Val.valuation_eval_bivariate χ.2.1 (hz χ) (h_ne_zero_883 χ) (derivative Φ)
    have h2 := Val.valuation_eval_bivariate χ.2.1 (hz χ) (h_ne_zero_883 χ) (has_deriv_at_linear_exp_action Φ)
    have h3 := (Val.map_pow_and_aeval_of_map_mul_right χ.2.1 (hz χ) p).mul ((hwy χ).exi_104 hy0 (hw0 χ))
    have h4 := (h1.exi_106 χ.2.1).mul (h2.exi_104 h_le_8703 (h_loc_16655 χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (exists_partial_specialization_lift x φ (has_deriv_at_linear_exp_action Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have h_loc_12721 : ∀ χ : ι, χ.1 (exists_primitive_element_of_finite_family j (c * f) hcf) / χ.1 (exists_primitive_element_of_finite_family j c hc) = (p.map σ).eval (valuation_subring_coordinate_criterion χ) / coordinate_exponent_2 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (valuation_subring_coordinate_criterion χ) T) /
        ((has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval (valuation_subring_coordinate_criterion χ) T) := fun χ => by
    have hc1 := Val.value_ne_zero_of_inverse χ.2.1 hc0 (Val.residue_condition_of_succ hc) (hwc χ)
    have e := (Val.residue_condition_of_succ (χ := χ.1) hcf).plane_interpolation_bound ((Val.residue_condition_of_succ hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let compatible_residue_maps : ℂ → ℂ[X] := fun z => (h_arg_10535.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, compatible_residue_maps (valuation_subring_coordinate_criterion χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [compatible_residue_maps, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.value_ne_zero_of_inverse χ.2.1 mul_vec_mem_kernel (Val.map_pow_and_aeval_of_map_mul_right χ.2.1 (hz χ) _) (hwq χ) h
  refine count_1 (ι := ι) (S := S) _ _ (fun χ => ⟨valuation_subring_coordinate_criterion χ, h_loc_665 χ, h_loc_6865 χ, h_loc_16655 χ⟩) rα
    (fun z => if compatible_residue_maps z.1 ≠ 0 then compatible_residue_maps z.1 else 1) padic_field_derivation (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans h_loc_7783)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.valuation_eval_bivariate χ.2.1 (hz χ) (h_loc_11880 χ) h_arg_10535
    rw [show h_arg_10535.eval₂ (aeval x).toRingHom α = 0 from h_loc_7882] at h
    have := h.plane_interpolation_bound (Val.exists_bounded_local_ideal_expansion χ.2.1)
    show ((h_arg_10535.map (mapRingHom σ)).map (evalRingHom (valuation_subring_coordinate_criterion χ))).eval (rα χ) = 0
    rw [← eval_eval_eq_map_eval_2]
    exact this
  · have hz' : valuation_subring_coordinate_criterion χ = valuation_subring_coordinate_criterion χ' := congrArg Subtype.val h1
    have wed_100 : ∀ (ξ : ι), valuation_subring_coordinate_criterion ξ = valuation_subring_coordinate_criterion χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((h_loc_19614 l).map (mapRingHom σ)).evalEval (valuation_subring_coordinate_criterion χ) (rα χ) / ((TorsionUniformization_1 l).map σ).eval (valuation_subring_coordinate_criterion χ)) := by
      intro ξ e1 e2 l
      have hb := Val.value_ne_zero_of_inverse ξ.2.1 (hB0 l) (Val.map_pow_and_aeval_of_map_mul_right ξ.2.1 (hz ξ) (TorsionUniformization_1 l)) (hwB ξ l)
      have h := (Val.residue_condition_of_succ (χ := ξ.1) (h_loc_20591 l)).mul (Val.map_pow_and_aeval_of_map_mul_right ξ.2.1 (hz ξ) (TorsionUniformization_1 l))
      rw [hrep l] at h
      have e := h.plane_interpolation_bound (Val.valuation_eval_bivariate ξ.2.1 (hz ξ) (h_loc_11880 ξ) (h_loc_19614 l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.residue_condition_of_succ (h_loc_20591 l)
    exact Subtype.ext (regular_character_ext hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (wed_100 χ rfl rfl) (wed_100 χ' hz'.symm h2.symm))
  · rw [h_loc_12721 χ, exists_valuation_representative_1 _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end absolute_value_bound_of_valuations

theorem absolute_value_bound_of_valuations : absolute_height_condition_25 := by
  intro field_data coeff_add_2 k K _ _ _ g G p x y a b j σ hgen hat hy h_loc_18941
  have : CharZero k := RingHom.charZero σ
  have h_loc_13677 := hat.1
  have h_inj_42 : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have h_loc_756 : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) h_loc_13677
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨h_arg_4564, h_arg_11382, -⟩ := hgen.2 x h_loc_756
  have := h_arg_11382
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, h_loc_13677, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, h_loc_11950⟩ := field_data.dedekind_condition_6 k K g j hgen ht
  obtain ⟨D, hD⟩ := field_data.leibniz k
  obtain ⟨Φ, -, h_cont_57, hΦ, h_le_4792⟩ := absolute_value_bound_of_valuations.exists_simple_specialized_root x φ h_arg_4564
  obtain ⟨h_diff_47, complex_function_pairing⟩ := absolute_value_bound_of_valuations.laurent_parameter_polynomial_relation D hD j x φ a h_loc_13677 h_loc_11950 Φ hΦ h_le_4792
  obtain ⟨-, -, weight_difference_bound⟩ := field_data.card_mul_error_le k K g j hgen ht
  have h_loc_10854 : ∀ f : K, ∃ c, c ≠ 0 ∧ regular_at_laurent_place j c ∧ regular_at_laurent_place j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := weight_difference_bound f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(absolute_value_bound_of_valuations.exists_partial_specialization_lift x φ (derivative Φ)) /
    absolute_value_bound_of_valuations.exists_partial_specialization_lift x φ (absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := h_loc_10854 f
  have h_loc_14387 : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h_loc_11950
    exact lt_irrefl 0 h_loc_11950
  obtain ⟨h_arg_12030, h_finite_60, -⟩ := hgen.2 φ h_loc_14387
  obtain ⟨h_arg_3871, -, nonvanishing_on_closed_ball_of_frequently, -, -⟩ := field_data.closure k K φ h_arg_12030 h_finite_60
  have height_ratio_le : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', regular_at_laurent_place j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => absolute_value_bound_of_valuations.exists_regular_denominator hφ nonvanishing_on_closed_ball_of_frequently h
  obtain ⟨n, gen, h_loc_20591, h_loc_18392⟩ := absolute_value_bound_of_valuations.exists_finite_bihomogeneous_relations hφ h_loc_11950 h_arg_3871
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose h_loc_19614 TorsionUniformization_1 hB0 hrep using fun l => absolute_value_bound_of_valuations.rep x α hα (gen l)
  obtain ⟨h_arg_10535, h_arg_8373, h_arg_8911, h_loc_7882⟩ := absolute_value_bound_of_valuations.exists_bivariate_relation_of_dim_le_one (k := k) x α
  obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i, h_arg_10535.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact h_arg_8373 (Polynomial.ext fun i => by simp [h i])
  have h_loc_1735 : aeval x (h_arg_10535.coeff i0) ≠ 0 := fun h =>
    mul_vec_mem_kernel ((transcendental_iff_injective.1 h_arg_4564) (h.trans (map_zero (aeval x)).symm))
  have hPL := (field_data.absolute_value_extension_laws k K g j hgen ht).1
  choose E hE using fun g' : K => absolute_value_bound_of_valuations.finite_exceptional_specializations (σ := σ) hφ h_loc_10854 height_ratio_le g'
  have good : ∀ g' T, T ∉ E g' → absolute_value_bound_of_valuations.Num_100 j σ φ hφ T g' :=
    fun g' T hT χ hχ h_lt_811 => hE g' χ hχ (h_lt_811 ▸ hT)
  classical
  let h_loc_15540 : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (absolute_value_bound_of_valuations.exists_partial_specialization_lift x φ (derivative Φ))⁻¹ ∪
    E (absolute_value_bound_of_valuations.exists_partial_specialization_lift x φ (absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (h_arg_10535.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (TorsionUniformization_1 l))⁻¹)
  refine ⟨absolute_value_bound_of_valuations.exists_primitive_element_of_finite_family j φ hφ, absolute_value_bound_of_valuations.exists_primitive_element_of_finite_family j (c * f) hcf, absolute_value_bound_of_valuations.exists_primitive_element_of_finite_family j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply h_inj_42; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, complex_function_pairing, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, absolute_value_bound_of_valuations.coeff_derivation_eq_derivative_coeff, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := coeff_add_2 (Φ.map (mapRingHom σ)) ((absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)) _ hΨ hmeas
    have h_loc_13536 : MeasureTheory.volume (h_loc_15540 : Set ℂ) = 0 := h_loc_15540.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h_loc_13536] with T hT
          simp only [h_loc_15540, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, abv_100⟩, h7⟩, h_loc_9582⟩, h_loc_102⟩ := hT
          exact absolute_value_bound_of_valuations.exists_power_sum_representation x y φ c f α hφ hc hcf G p Φ h_arg_10535 i0 d gen h_loc_19614 TorsionUniformization_1 hy hy0 h_le_4792
              h_diff_47 hc0
            hf hΦ h_loc_7882 h_arg_8911 h_loc_1735 hB0 hrep h_loc_18392 h_loc_20591 hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ abv_100) (good _ _ h7) (good _ _ h_loc_9582)
            (fun l => good _ _ (h_loc_102 l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((absolute_value_bound_of_valuations.has_deriv_at_linear_exp_action Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * paired_integrals_eq_diagonal (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * paired_integrals_eq_diagonal (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans h_cont_57
      _ = (d : ℝ≥0∞) ^ 2 * paired_integrals_eq_diagonal (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := h_loc_18941

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
