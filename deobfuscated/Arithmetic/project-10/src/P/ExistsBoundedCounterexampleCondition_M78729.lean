module
public import P.IsEtalePolynomialPresentation_M20256

public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma constant_coeff_map_2 (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma weierstrass_equation_map (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : satisfies_weierstrass_equation W P) : satisfies_weierstrass_equation (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constant_coeff_map_2, h1], by simp [constant_coeff_map_2, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma map_weierstrass_point_relation (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : formal_point_relation W P Q S) :
    formal_point_relation (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, abv_100⟩ := h
  refine ⟨l.map f, n.map f, by simp [constant_coeff_map_2, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) abv_100

private lemma weierstrass_equation_expand (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : satisfies_weierstrass_equation W P) :
    satisfies_weierstrass_equation W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma derivative_expand_1 (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma formal_log_expand (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : formal_curve_condition W P φ) :
    formal_curve_condition W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : weierstrass_series_eval_1 W (expand q hq P.1, expand q hq P.2) = expand q hq (weierstrass_series_eval_1 W P) := by
    simp [weierstrass_series_eval_1, expand_C, map_ofNat]
  rw [hu, derivative_expand_1, derivative_expand_1, ← h2, map_mul]
  ring

end Maps

section WeightedSequenceRelations

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def reduction_series_condition (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, curve_series_relation W P φ ∧
    is_etale_polynomial_presentation (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma residue_condition_at_origin : reduction_series_condition W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma reduction_series_condition.analytic_coordinates_of_denominator_ne_zero (hT : exists_formal_weierstrass_point_relation) (hL : formal_curve_condition_neg_sub) (hE : unique_etale_presentation_and_transcendence)
    (hC : weierstrass_polynomial_estimate_3) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : reduction_series_condition W p ι φ R) (h₂ : reduction_series_condition W p ι ψ S) :
    reduction_series_condition W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, h_lt_508⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have h_loc_2425 := weierstrass_equation_map (Int.castRingHom ℚ) hT'
  have exh_100 := hL ℚ _ _ _ _ φ ψ (weierstrass_equation_map _ hP) (weierstrass_equation_map _ hQ) h_loc_2425
    (map_weierstrass_point_relation _ hcol) hφ hψ
  have h_mem_1604 := weierstrass_equation_map (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ h_mem_1604).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (weierstrass_equation_map _ hP) (weierstrass_equation_map _ hQ)
    h_mem_1604 (map_weierstrass_point_relation _ hcol) hPR h_lt_508 hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', exh_100⟩, hU' ▸ hU⟩

private lemma reduction_series_condition.exi_106 (hT : exists_formal_weierstrass_point_relation) (hL : formal_curve_condition_neg_sub) (hE : unique_etale_presentation_and_transcendence)
    (hC : weierstrass_polynomial_estimate_3) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : reduction_series_condition W p ι φ R) : reduction_series_condition W p ι (-φ) (-R) := by
  simpa using h.analytic_coordinates_of_denominator_ne_zero hT hL hE hC hι (residue_condition_at_origin W p ι)

private lemma reduction_series_condition.add (hT : exists_formal_weierstrass_point_relation) (hL : formal_curve_condition_neg_sub) (hE : unique_etale_presentation_and_transcendence)
    (hC : weierstrass_polynomial_estimate_3) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : reduction_series_condition W p ι φ R) (h₂ : reduction_series_condition W p ι ψ S) :
    reduction_series_condition W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.analytic_coordinates_of_denominator_ne_zero hT hL hE hC hι h₂).exi_106 hT hL hE hC hι)

private lemma reduction_series_condition.point_condition_zsmul (hT : exists_formal_weierstrass_point_relation) (hL : formal_curve_condition_neg_sub) (hE : unique_etale_presentation_and_transcendence)
    (hC : weierstrass_polynomial_estimate_3) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : reduction_series_condition W p ι φ R) (m : ℤ) : reduction_series_condition W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using residue_condition_at_origin W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.exi_106 hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma reduction_series_condition.exists_dual_tangent_expansion (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : reduction_series_condition W p ι φ R) :
    reduction_series_condition W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨weierstrass_equation_expand p hp hP, ?_⟩, ?_⟩
  · simpa using formal_log_expand p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma reduction_series_condition.deep (hD : elliptic_polynomial_integrality) {ψ : ℚ⟦X⟧} (h : reduction_series_condition W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma formal_series_frobenius_congruence (hT : exists_formal_weierstrass_point_relation) (hL : formal_curve_condition_neg_sub)
    (hE : unique_etale_presentation_and_transcendence) (hC : weierstrass_polynomial_estimate_3) (hG : elliptic_polynomial_bound_1) (hB : bad_reduction_trace_square_condition)
    (hD : elliptic_polynomial_integrality) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : curve_series_relation W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-frobenius_trace W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      frobenius_trace_1 W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have h_loc_6280 := weierstrass_equation_map (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ h_loc_6280).1
  have h0 : reduction_series_condition W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.exists_dual_tangent_expansion F hF
  have h2 := h1.exists_dual_tangent_expansion F hF
  have hc : reduction_series_condition W p ι _ (endomorphism_combination (W.map (Int.castRingHom (ZMod p))) F p
      (-frobenius_trace W p) (frobenius_trace_1 W p) R) :=
    ((h0.point_condition_zsmul hT hL hE hC hι p).add hT hL hE hC hι
      (h1.point_condition_zsmul hT hL hE hC hι (-frobenius_trace W p))).add hT hL hE hC hι
      (h2.point_condition_zsmul hT hL hE hC hι (frobenius_trace_1 W p))
  have hz : endomorphism_combination (W.map (Int.castRingHom (ZMod p))) F p (-frobenius_trace W p)
      (frobenius_trace_1 W p) R = 0 := by
    by_cases h_loc_9509 : (p : ℤ) ∣ W.Δ
    · simpa [frobenius_trace_1, h_loc_9509] using (hB W p h_loc_9509).2 K F hF R
    · have hε : frobenius_trace_1 W p = 1 := by simp [frobenius_trace_1, h_loc_9509]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [endomorphism_combination]
      have trace_bound_of_entry_bounds := (hE (ZMod p) K _ ι hι _ h_loc_6280).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p h_loc_9509).2 K F hF x y hxy trace_bound_of_entry_bounds
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize endomorphism_combination _ F p (-frobenius_trace W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (weierstrass_equation_map _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end WeightedSequenceRelations

private lemma coeff_linear_combination_1 (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-frobenius_trace W p) • PowerSeries.expand p hp φ +
      frobenius_trace_1 W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then frobenius_trace W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then frobenius_trace_1 W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem prime_weierstrass_polynomial_bound : curve_series_condition := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := formal_series_frobenius_congruence hT hL hE hC hG hB hD hι F hF hP n
  rwa [coeff_linear_combination_1] at this

end Corollaries_1
