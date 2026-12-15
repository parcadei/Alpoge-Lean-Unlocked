module
public import P.PolynomialSizeBounds_M02302
import P.ContDiffClmApplyOfContDiff_M74472

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section projective_valuation_matrix_condition
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem comp_eval_nested (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (eval_nested_mv_polynomial c x) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [eval_nested_mv_polynomial]
  · intro i; cases i <;> simp [eval_nested_mv_polynomial]

private theorem map_eval_nested_mv_polynomial (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_eval_nested]; rfl

private theorem derivation_eval_nested_polynomial (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [eval_polynomial_mv_polynomial, Polynomial.hom_eval₂, comp_eval_nested]

private theorem solution_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : graded_configuration_bound I c) : graded_configuration_bound I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem presentation_map {Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : local_taylor_congruence.DifferentialGenericPoint 𝓜 c T Θ v) :
    local_taylor_congruence.DifferentialGenericPoint 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_eval_nested_mv_polynomial]; exact h1.map φ, by rw [← derivation_eval_nested_polynomial, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_eval_nested_mv_polynomial, ← derivation_eval_nested_polynomial, ← map_mul, h3 f]

end projective_valuation_matrix_condition

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem verschiebung_iterate_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem frobenius_iterate_coeff_zero [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem analytic_factor_vanishes [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_iterate_mul]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem witt_simple_root_unique [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (analytic_factor_vanishes hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem is_unit_of_is_unit_constant_coeff [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem char_p_of_padic_map {A : Type} [CommRing A] [Nontrivial A] (f : padic_matrix_set_transform p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section DifferentialMatrixModel
variable {C : Type} [CommRing C] (g : Polynomial C)

private def adjoin_root_to_fraction_ring : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem adjoin_root_fraction_map_of (a : C) :
    adjoin_root_to_fraction_ring g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem adjoin_root_fraction_injective (hg : g.Monic) : Function.Injective (adjoin_root_to_fraction_ring g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoin_root_to_fraction_ring g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoin_root_to_fraction_ring, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem is_reduced_adjoin_root {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end DifferentialMatrixModel

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → WittVector p (padic_matrix_set_transform p))

private abbrev prime_polynomial_data (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (padic_matrix_set_transform p)

private def polynomial_generator : γ → prime_polynomial_data p s η := fun g => C ((c g).coeff 0)

private def prime_polynomial_generators (p s : ℕ) [Fact p.Prime] : Fin s → prime_polynomial_data p s η :=
  fun i => X (Sum.inl i, 0)

private def padic_coordinate_polynomial : prime_polynomial_data p s η :=
  eval_nested_mv_polynomial (polynomial_generator η (s := s) c) (prime_polynomial_generators η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev polynomial_data : Type := Localization.Away (padic_coordinate_polynomial η 𝓜 c)

private def localized_polynomial : Polynomial (polynomial_data η 𝓜 c) :=
  𝓜.W.map ((algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c)).comp
    (eval_nested_mv_polynomial (polynomial_generator η c) (prime_polynomial_generators η p s)))

private abbrev localized_polynomial_adjoin_root : Type := AdjoinRoot (localized_polynomial η 𝓜 c)

private def coefficient_specialization_hom : prime_polynomial_data p s η →+* localized_polynomial_adjoin_root η 𝓜 c :=
  (AdjoinRoot.of (localized_polynomial η 𝓜 c)).comp (algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c))

private def witt_vector_family_1 : γ → WittVector p (localized_polynomial_adjoin_root η 𝓜 c) :=
  fun g => WittVector.map ((coefficient_specialization_hom η 𝓜 c).comp C) (c g)

private def witt_coordinates : Fin s → WittVector p (localized_polynomial_adjoin_root η 𝓜 c) :=
  fun i => WittVector.mk p fun j => coefficient_specialization_hom η 𝓜 c (X (Sum.inl i, j))

private theorem prime_generators_comp {S : Type} [CommRing S] (μ : polynomial_data η 𝓜 c →+* S) (x : S) :
    (localized_polynomial η 𝓜 c).eval₂ μ x =
      eval_polynomial_mv_polynomial ((μ.comp (algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c))) ∘ polynomial_generator η c)
        ((μ.comp (algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c))) ∘ prime_polynomial_generators η p s) x 𝓜.W := by
  unfold localized_polynomial eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_eval_nested]

private theorem localized_root_vanishes :
    eval_polynomial_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c) (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s)
      (AdjoinRoot.root (localized_polynomial η 𝓜 c)) 𝓜.W = 0 := by
  have := prime_generators_comp η 𝓜 c (AdjoinRoot.of (localized_polynomial η 𝓜 c))
    (AdjoinRoot.root (localized_polynomial η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem specialization_is_unit : IsUnit (coefficient_specialization_hom η 𝓜 c (padic_coordinate_polynomial η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (padic_coordinate_polynomial η 𝓜 c)).map (AdjoinRoot.of _)

private theorem specialized_polynomial_generator_is_unit :
    IsUnit (coefficient_specialization_hom η 𝓜 c (eval_nested_mv_polynomial (polynomial_generator η (s := s) c) (prime_polynomial_generators η p s) 𝓜.dl)) := by
  have h : IsUnit (coefficient_specialization_hom η 𝓜 c (eval_nested_mv_polynomial (polynomial_generator η (s := s) c) (prime_polynomial_generators η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := specialization_is_unit η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem specialized_variable_is_unit (j : η) : IsUnit (coefficient_specialization_hom η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (coefficient_specialization_hom η 𝓜 c (eval_nested_mv_polynomial (polynomial_generator η (s := s) c) (prime_polynomial_generators η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := specialization_is_unit η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem graded_bound_specialization {I : Ideal (MvPolynomial γ ℤ)} (hc : graded_configuration_bound I c) :
    graded_configuration_bound I (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η (s := s) c) :=
  solution_map ((coefficient_specialization_hom η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem localized_root_derivative_relation {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) :
    IsUnit (eval_polynomial_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c) (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s)
      (AdjoinRoot.root (localized_polynomial η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (eval_nested_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c) (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s) 𝓜.dl) := by
    rw [← map_eval_nested_mv_polynomial]; exact specialized_polynomial_generator_is_unit η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * eval_polynomial_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c)
    (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s) (AdjoinRoot.root _) (𝓜.el f)) (graded_bound_specialization η 𝓜 c hc) hd
    (localized_root_vanishes η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem localized_polynomial_separable {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) : (localized_polynomial η 𝓜 c).Separable := by
  have h := localized_root_derivative_relation η 𝓜 c hM hc
  have e : eval_polynomial_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c) (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s)
      (AdjoinRoot.root (localized_polynomial η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (localized_polynomial η 𝓜 c)) := by
    have hd : Polynomial.derivative (localized_polynomial η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c)).comp
          (eval_nested_mv_polynomial (polynomial_generator η c) (prime_polynomial_generators η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_eval_nested]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (localized_polynomial η 𝓜 c))
  have h1 : AdjoinRoot.mk (localized_polynomial η 𝓜 c) (Polynomial.derivative (localized_polynomial η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem vector_family_eq_comp :
    WittVector.constantCoeff ∘ witt_vector_family_1 η 𝓜 c = coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c := by
  funext g; simp [witt_vector_family_1, polynomial_generator, WittVector.map_coeff]

private theorem coordinates_eq_comp :
    WittVector.constantCoeff ∘ witt_coordinates η 𝓜 c = coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s := by
  funext i; simp [witt_coordinates, prime_polynomial_generators]

private theorem exists_series_with_root_constant {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) [Nontrivial (localized_polynomial_adjoin_root η 𝓜 c)] :
    ∃ (Θ : WittVector p (localized_polynomial_adjoin_root η 𝓜 c)) (v : Φ → WittVector p (localized_polynomial_adjoin_root η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (localized_polynomial η 𝓜 c) ∧
      local_taylor_congruence.DifferentialGenericPoint 𝓜 (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) Θ v := by
  have : CharP (localized_polynomial_adjoin_root η 𝓜 c) p := char_p_of_padic_map ((coefficient_specialization_hom η 𝓜 c).comp C)
  have scaled_root_bound : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (localized_polynomial_adjoin_root η 𝓜 c)),
      (eval_polynomial_mv_polynomial (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) θ a).coeff 0 =
        eval_polynomial_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c) (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s) (θ.coeff 0) a := by
    intro a θ
    have := derivation_eval_nested_polynomial WittVector.constantCoeff (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) θ a
    rw [vector_family_eq_comp, coordinates_eq_comp] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (eval_nested_mv_polynomial (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) f).coeff 0 =
        eval_nested_mv_polynomial (coefficient_specialization_hom η 𝓜 c ∘ polynomial_generator η c) (coefficient_specialization_hom η 𝓜 c ∘ prime_polynomial_generators η p s) f := by
    intro f
    have := map_eval_nested_mv_polynomial WittVector.constantCoeff (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) f
    rw [vector_family_eq_comp, coordinates_eq_comp] at this
    exact this
  obtain ⟨Θ, hΘ, h_le_3767⟩ := local_taylor_congruence.intermediate_field_integrality_condition.local_taylor_congruence_1 p (localized_polynomial_adjoin_root η 𝓜 c) 1
    (𝓜.W.map (eval_nested_mv_polynomial (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (localized_polynomial η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := scaled_root_bound 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (localized_polynomial η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, localized_root_vanishes] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := scaled_root_bound (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (localized_polynomial η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (localized_root_derivative_relation η 𝓜 c hM hc))
  have hdl : IsUnit (eval_nested_mv_polynomial (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) 𝓜.dl) := by
    apply is_unit_of_is_unit_constant_coeff
    rw [hat, ← map_eval_nested_mv_polynomial]
    exact specialized_polynomial_generator_is_unit η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * eval_polynomial_mv_polynomial (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) Θ (𝓜.el f),
    (h_le_3767 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem witt_coeff_specialization [Nontrivial (localized_polynomial_adjoin_root η 𝓜 c)] :
    ∃ u : η → (WittVector p (localized_polynomial_adjoin_root η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (localized_polynomial_adjoin_root η 𝓜 c)).coeff k = coefficient_specialization_hom η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (localized_polynomial_adjoin_root η 𝓜 c) p := char_p_of_padic_map ((coefficient_specialization_hom η 𝓜 c).comp C)
  refine ⟨fun j => (is_unit_of_is_unit_constant_coeff
    (x := WittVector.mk p fun k => coefficient_specialization_hom η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact specialized_variable_is_unit η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem map_witt_eval_1 {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (padic_matrix_set_transform p) S'] {dep : ι → ℕ}
    (f : padic_matrix_set_transform p →+* S) (φ : S →+* S') (hf : algebraMap (padic_matrix_set_transform p) S' = φ.comp f) (z : WittCoordinateLift p ι S)
    (Q : Pol_101 (padic_matrix_set_transform p) dep) :
    ev (padic_matrix_set_transform p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem witt_map_laurent_coordinates {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : WittCoordinateLift p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section DifferentialCoordinateSystem
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (c : γ → WittVector p (padic_matrix_set_transform p))

private theorem specialization_comp_injective {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) {z : localized_polynomial_adjoin_root η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : localized_polynomial_adjoin_root η 𝓜 c →+* F),
      Function.Injective (ψ.comp (coefficient_specialization_hom η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : padic_coordinate_polynomial η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (polynomial_data η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (padic_coordinate_polynomial η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have hlo_156 : (1 : localized_polynomial_adjoin_root η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (localized_polynomial η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (localized_polynomial η 𝓜 c)), Subsingleton.elim (1 : polynomial_data η 𝓜 c) 0]
    rw [← mul_one z, hlo_156, mul_zero]
  have : IsDomain (polynomial_data η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := adjoin_root_fraction_injective (localized_polynomial η 𝓜 c) (𝓜.monic.1.map _)
  have h_loc_10644 := is_reduced_adjoin_root
    (h := (localized_polynomial η 𝓜 c).map (algebraMap _ (FractionRing (polynomial_data η 𝓜 c))))
    (localized_polynomial_separable η 𝓜 c hM hc).map
  have hz' : adjoin_root_to_fraction_ring (localized_polynomial η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, h_loc_12673⟩ : ∃ Q : Ideal (AdjoinRoot ((localized_polynomial η 𝓜 c).map
      (algebraMap _ (FractionRing (polynomial_data η 𝓜 c))))), Q.IsPrime ∧
        adjoin_root_to_fraction_ring (localized_polynomial η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoin_root_to_fraction_ring (localized_polynomial η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (h_loc_10644.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((localized_polynomial η 𝓜 c).map (algebraMap _ (FractionRing (polynomial_data η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoin_root_to_fraction_ring (localized_polynomial η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoin_root_to_fraction_ring (localized_polynomial η 𝓜 c))).comp (coefficient_specialization_hom η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (polynomial_data η 𝓜 c) (FractionRing (polynomial_data η 𝓜 c))
          (algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c) a)) := fun a => by
      simp only [coefficient_specialization_hom, RingHom.comp_apply]
      exact congrArg κ (adjoin_root_fraction_map_of _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (padic_coordinate_polynomial η 𝓜 c)) (polynomial_data η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (polynomial_data η 𝓜 c) (FractionRing (polynomial_data η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply h_loc_12673
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem witt_point_eval_injective {n : ℕ} (P : AnalyticCoordinateData (padic_matrix_set_transform p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (padic_matrix_set_transform p) Ω] T Θ (v : WittCoordinateLift p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), WittCoordinatePoint 𝓜 p c T Θ v →
      Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T) →
      ev (padic_matrix_set_transform p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {h_arg_5988 : WittVector p (localized_polynomial_adjoin_root η 𝓜 c)} {successor_relation_term : Φ → WittVector p (localized_polynomial_adjoin_root η 𝓜 c)}
    (hU : local_taylor_congruence.DifferentialGenericPoint 𝓜 (witt_vector_family_1 η 𝓜 c) (witt_coordinates η 𝓜 c) h_arg_5988 successor_relation_term)
    (weight_sequence_element_2 : η → (WittVector p (localized_polynomial_adjoin_root η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : localized_polynomial_adjoin_root η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (coefficient_specialization_hom η 𝓜 c))) :
    ψ (eval₂ ((coefficient_specialization_hom η 𝓜 c).comp C) (fun w => (Sum.elim successor_relation_term (Sum.elim
      (fun j => (weight_sequence_element_2 j : WittVector p _)) fun j => ((weight_sequence_element_2 j)⁻¹ : (WittVector p (localized_polynomial_adjoin_root η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (padic_matrix_set_transform p) F := (ψ.comp ((coefficient_specialization_hom η 𝓜 c).comp C)).toAlgebra
  let emb : RelationTerm (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have h_loc_6245 : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have exi_115 : ∀ Q' : AnalyticCoordinateData (padic_matrix_set_transform p) n (Fin s),
      ev (padic_matrix_set_transform p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (witt_coordinates η 𝓜 c i)) Q' =
        ψ (coefficient_specialization_hom η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [map_witt_eval_1 ((coefficient_specialization_hom η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((coefficient_specialization_hom η 𝓜 c).comp C) (fun w => (witt_coordinates η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((coefficient_specialization_hom η 𝓜 c).comp C) ((coefficient_specialization_hom η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((coefficient_specialization_hom η 𝓜 c).comp C) (coefficient_specialization_hom η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = coefficient_specialization_hom η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = coefficient_specialization_hom η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (witt_coordinates η 𝓜 c i))) := by
    intro a b h
    rw [exi_115, exi_115] at h
    exact rename_injective emb h_loc_6245 (hψ h)
  have exists_ad_nilpotent_eigenvector_of_row_pairings := presentation_map 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ witt_vector_family_1 η 𝓜 c =
      fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) F) (c g) := by
    funext g; ext j; simp [witt_vector_family_1, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have h0 := hgen F (fun i => WittVector.map ψ (witt_coordinates η 𝓜 c i)) (WittVector.map ψ h_arg_5988)
    (fun f => WittVector.map ψ (successor_relation_term f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (weight_sequence_element_2 j)) exists_ad_nilpotent_eigenvector_of_row_pairings hinj
  rw [← witt_map_laurent_coordinates, map_witt_eval_1 ((coefficient_specialization_hom η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end DifferentialCoordinateSystem

theorem prime_finite_family_condition : polynomial_size_number_field_degree_condition := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u exists_ad_nilpotent_eigenvector_of_row_pairings
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := char_p_of_padic_map (algebraMap (padic_matrix_set_transform p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
  have h_loc_14615 : local_taylor_congruence.DifferentialGenericPoint 𝓜 cS T Θ v := exists_ad_nilpotent_eigenvector_of_row_pairings
  let β₀ : prime_polynomial_data p s η →+* S := eval₂Hom (algebraMap (padic_matrix_set_transform p) S) fun weighted_polynomial_degree =>
    (Sum.elim T (fun j => (u j : WittVector p S)) weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2
  have h_loc_18879 : β₀ ∘ polynomial_generator η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, polynomial_generator, cS, WittVector.map_coeff]
  have h_le_8613 : β₀ ∘ prime_polynomial_generators η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, prime_polynomial_generators]
  have h_loc_17078 : IsUnit (β₀ (padic_coordinate_polynomial η 𝓜 c)) := by
    change IsUnit (β₀ (eval_nested_mv_polynomial (polynomial_generator η (s := s) c) (prime_polynomial_generators η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, map_eval_nested_mv_polynomial, h_loc_18879, h_le_8613, ← map_eval_nested_mv_polynomial, map_prod]
    refine (h_loc_14615.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : polynomial_data η 𝓜 c →+* S := IsLocalization.Away.lift (padic_coordinate_polynomial η 𝓜 c) h_loc_17078
  have hμ : μ.comp (algebraMap (prime_polynomial_data p s η) (polynomial_data η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_loc_17078
  have scaled_root_bound : (localized_polynomial η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [prime_generators_comp, hμ, h_loc_18879, h_le_8613]
    have := derivation_eval_nested_polynomial WittVector.constantCoeff cS T Θ 𝓜.W
    rw [h_loc_14615.2.1, map_zero] at this
    exact this.symm
  let φ : localized_polynomial_adjoin_root η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) scaled_root_bound
  have hφ : ∀ a, φ (coefficient_specialization_hom η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, coefficient_specialization_hom, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (localized_polynomial_adjoin_root η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨h_arg_5988, successor_relation_term, h_le_3767, hU⟩ := exists_series_with_root_constant η 𝓜 c hM hc
  obtain ⟨weight_sequence_element_2, h_loc_11646⟩ := witt_coeff_specialization η 𝓜 c
  have hP : WittVector.map φ ∘ witt_vector_family_1 η 𝓜 c = cS := by
    funext g; ext j; simp [witt_vector_family_1, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ witt_coordinates η 𝓜 c = T := by
    funext i; ext j; simp [witt_coordinates, WittVector.map_coeff, hφ, β₀]
  have hS' := presentation_map 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ h_arg_5988 = Θ := by
    refine witt_simple_root_unique (𝓜.W.map (eval_nested_mv_polynomial cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact h_loc_14615.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, h_le_3767, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_mem_621 : graded_configuration_bound I cS := solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_mem_621 h_loc_14615.1 h_loc_14615.2.1 h_loc_14615.2.2).1).map
        WittVector.constantCoeff
  have wed_100 : (fun f => WittVector.map φ (successor_relation_term f)) = v := by
    funext f
    apply h_loc_14615.1.mul_left_cancel
    rw [h_loc_14615.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (weight_sequence_element_2 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, h_loc_11646, hφ, β₀]
  have hf : algebraMap (padic_matrix_set_transform p) S = φ.comp ((coefficient_specialization_hom η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : WittCoordinateLift p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim successor_relation_term (Sum.elim (fun j => (weight_sequence_element_2 j : WittVector p _))
        fun j => ((weight_sequence_element_2 j)⁻¹ : (WittVector p (localized_polynomial_adjoin_root η 𝓜 c))ˣ)) l) := by
    rw [witt_map_laurent_coordinates, wed_100]
    simp only [hu]
  rw [e, map_witt_eval_1 ((coefficient_specialization_hom η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, h_lt_119⟩ := specialization_comp_injective η 𝓜 c hM hc hz
  exact h_lt_119 (witt_point_eval_injective η 𝓜 c P hgen hU weight_sequence_element_2 ψ hψ)

end w_arith.V.CoprimeSumHypotheses
