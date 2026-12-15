module
public import P.MapEvalNestedMvPolynomial_M43709
public import P.ContDiffClmApplyOfContDiff_M74472

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_condition_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem verschiebung_iterate_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem frobenius_iterate_coeff_zero [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem analytic_factor_vanishes [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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

theorem witt_simple_root_unique [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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

theorem is_unit_of_is_unit_constant_coeff [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B)
  (c : γ → WittVector p (padic_matrix_set_transform p))

abbrev prime_polynomial_data (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (padic_matrix_set_transform p)

def polynomial_generator : γ → prime_polynomial_data p s := fun g => C ((c g).coeff 0)

def prime_polynomial_generators (p s : ℕ) [Fact p.Prime] : Fin s → prime_polynomial_data p s := fun i => X (i, 0)

def padic_coordinate_polynomial : prime_polynomial_data p s := eval_nested_mv_polynomial (polynomial_generator (s := s) c) (prime_polynomial_generators p s) 𝓜.dl

abbrev polynomial_data : Type := Localization.Away (padic_coordinate_polynomial 𝓜 c)

def localized_polynomial : Polynomial (polynomial_data 𝓜 c) :=
  𝓜.W.map ((algebraMap (prime_polynomial_data p s) (polynomial_data 𝓜 c)).comp (eval_nested_mv_polynomial (polynomial_generator c) (prime_polynomial_generators p s)))

abbrev localized_polynomial_adjoin_root : Type := AdjoinRoot (localized_polynomial 𝓜 c)

def coefficient_specialization_hom : prime_polynomial_data p s →+* localized_polynomial_adjoin_root 𝓜 c :=
  (AdjoinRoot.of (localized_polynomial 𝓜 c)).comp (algebraMap (prime_polynomial_data p s) (polynomial_data 𝓜 c))

def witt_vector_family_1 : γ → WittVector p (localized_polynomial_adjoin_root 𝓜 c) :=
  fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) (localized_polynomial_adjoin_root 𝓜 c)) (c g)

def witt_coordinates : Fin s → WittVector p (localized_polynomial_adjoin_root 𝓜 c) :=
  fun i => WittVector.mk p fun j => coefficient_specialization_hom 𝓜 c (X (i, j))

theorem specialization_eq_algebra_map_1 (k : padic_matrix_set_transform p) : coefficient_specialization_hom 𝓜 c (C k) = algebraMap (padic_matrix_set_transform p) (localized_polynomial_adjoin_root 𝓜 c) k := rfl

theorem prime_generators_comp {S : Type} [CommRing S] (μ : polynomial_data 𝓜 c →+* S) (x : S) :
    (localized_polynomial 𝓜 c).eval₂ μ x =
      eval_polynomial_mv_polynomial ((μ.comp (algebraMap (prime_polynomial_data p s) (polynomial_data 𝓜 c))) ∘ polynomial_generator c)
        ((μ.comp (algebraMap (prime_polynomial_data p s) (polynomial_data 𝓜 c))) ∘ prime_polynomial_generators p s) x 𝓜.W := by
  unfold localized_polynomial eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_eval_nested]

theorem localized_root_vanishes :
    eval_polynomial_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s)
      (AdjoinRoot.root (localized_polynomial 𝓜 c)) 𝓜.W = 0 := by
  have := prime_generators_comp 𝓜 c (AdjoinRoot.of (localized_polynomial 𝓜 c))
    (AdjoinRoot.root (localized_polynomial 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem specialization_is_unit : IsUnit (coefficient_specialization_hom 𝓜 c (padic_coordinate_polynomial 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (padic_coordinate_polynomial 𝓜 c)).map (AdjoinRoot.of _)

theorem graded_bound_specialization {I : Ideal (MvPolynomial γ ℤ)} (hc : graded_configuration_bound I c) :
    graded_configuration_bound I (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) :=
  solution_map ((coefficient_specialization_hom 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem localized_root_derivative_relation {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) :
    IsUnit (eval_polynomial_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s)
      (AdjoinRoot.root (localized_polynomial 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (eval_nested_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s) 𝓜.dl) := by
    rw [← map_eval_nested_mv_polynomial]; exact specialization_is_unit 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * eval_polynomial_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c)
    (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s) (AdjoinRoot.root _) (𝓜.el f)) (graded_bound_specialization 𝓜 c hc) hd
    (localized_root_vanishes 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem char_p_of_padic_map {A : Type} [CommRing A] [Nontrivial A] (f : padic_matrix_set_transform p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem vector_family_eq_comp :
    WittVector.constantCoeff ∘ witt_vector_family_1 𝓜 c = coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c := by
  funext g; simp [witt_vector_family_1, polynomial_generator, WittVector.map_coeff, specialization_eq_algebra_map_1]

theorem coordinates_eq_comp :
    WittVector.constantCoeff ∘ witt_coordinates 𝓜 c = coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s := by
  funext i; simp [witt_coordinates, prime_polynomial_generators]

theorem exists_series_with_root_constant {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I)
    (hc : graded_configuration_bound I c) [Nontrivial (localized_polynomial_adjoin_root 𝓜 c)] :
    ∃ (Θ : WittVector p (localized_polynomial_adjoin_root 𝓜 c)) (v : Φ → WittVector p (localized_polynomial_adjoin_root 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (localized_polynomial 𝓜 c) ∧
      DifferentialGenericPoint 𝓜 (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) Θ v := by
  have : CharP (localized_polynomial_adjoin_root 𝓜 c) p := char_p_of_padic_map ((coefficient_specialization_hom 𝓜 c).comp C)
  have scaled_root_bound : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (localized_polynomial_adjoin_root 𝓜 c)),
      (eval_polynomial_mv_polynomial (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) θ a).coeff 0 =
        eval_polynomial_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s) (θ.coeff 0) a := by
    intro a θ
    have := derivation_eval_nested_polynomial WittVector.constantCoeff (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) θ a
    rw [vector_family_eq_comp, coordinates_eq_comp] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (eval_nested_mv_polynomial (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) f).coeff 0 =
        eval_nested_mv_polynomial (coefficient_specialization_hom 𝓜 c ∘ polynomial_generator c) (coefficient_specialization_hom 𝓜 c ∘ prime_polynomial_generators p s) f := by
    intro f
    have := map_eval_nested_mv_polynomial WittVector.constantCoeff (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) f
    rw [vector_family_eq_comp, coordinates_eq_comp] at this
    exact this
  obtain ⟨Θ, hΘ, h_le_3767⟩ := local_taylor_congruence.intermediate_field_integrality_condition.local_taylor_congruence_1 p (localized_polynomial_adjoin_root 𝓜 c) 1
    (𝓜.W.map (eval_nested_mv_polynomial (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (localized_polynomial 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := scaled_root_bound 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (localized_polynomial 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, localized_root_vanishes] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := scaled_root_bound (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (localized_polynomial 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (localized_root_derivative_relation 𝓜 c hM hc))
  have hdl : IsUnit (eval_nested_mv_polynomial (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) 𝓜.dl) := by
    apply is_unit_of_is_unit_constant_coeff
    rw [hat, ← map_eval_nested_mv_polynomial]
    exact specialization_is_unit 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * eval_polynomial_mv_polynomial (witt_vector_family_1 𝓜 c) (witt_coordinates 𝓜 c) Θ (𝓜.el f),
    (h_le_3767 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem exists_padic_polynomial_transform {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v) :
    ∃ φ : localized_polynomial_adjoin_root 𝓜 c →+* S,
      (∀ q, φ (coefficient_specialization_hom 𝓜 c q) = eval₂ (algebraMap (padic_matrix_set_transform p) S) (fun weighted_polynomial_degree => (T weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2) q) ∧
        φ (AdjoinRoot.root (localized_polynomial 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
  let β₀ : prime_polynomial_data p s →+* S := eval₂Hom (algebraMap (padic_matrix_set_transform p) S) fun weighted_polynomial_degree => (T weighted_polynomial_degree.1).coeff weighted_polynomial_degree.2
  have h_loc_18879 : β₀ ∘ polynomial_generator c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, polynomial_generator, cS, WittVector.map_coeff]
  have h_le_8613 : β₀ ∘ prime_polynomial_generators p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, prime_polynomial_generators]
  have h_loc_17078 : IsUnit (β₀ (padic_coordinate_polynomial 𝓜 c)) := by
    rw [padic_coordinate_polynomial, map_eval_nested_mv_polynomial, h_loc_18879, h_le_8613, ← map_eval_nested_mv_polynomial]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings.1.map _
  let μ : polynomial_data 𝓜 c →+* S := IsLocalization.Away.lift (padic_coordinate_polynomial 𝓜 c) h_loc_17078
  have hμ : μ.comp (algebraMap (prime_polynomial_data p s) (polynomial_data 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_loc_17078
  have scaled_root_bound : (localized_polynomial 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [prime_generators_comp, hμ, h_loc_18879, h_le_8613]
    have := derivation_eval_nested_polynomial WittVector.constantCoeff cS T Θ 𝓜.W
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) scaled_root_bound, fun q => ?_, AdjoinRoot.lift_root scaled_root_bound⟩
  simp only [coefficient_specialization_hom, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem eval_frobenius_scaling {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CommRing S']
    [Algebra (padic_matrix_set_transform p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (padic_matrix_set_transform p) S k) = algebraMap (padic_matrix_set_transform p) S' k) (z : WittCoordinateLift p ι S) (Q : Pol_101 (padic_matrix_set_transform p) dep) :
    ev (padic_matrix_set_transform p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (padic_matrix_set_transform p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_condition_3
