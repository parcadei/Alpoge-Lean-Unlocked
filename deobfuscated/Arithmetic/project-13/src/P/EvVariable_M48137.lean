import P.ExistsValuationAdaptedCoordinates_M69979
import P.WeightedNormMulLe_M19410
import P.WittEvaluationSubmoduleLaws_M84070
import P.FinitePlaceEvalBound_M75967
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
namespace w_arith.IndependentTriple
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V

def extended_witt_coordinate_lift {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : WittCoordinateLift p ι S) (Z : φ → WittCoordinateLift p ζ S)
    (β : φ → WittVector p S) : WittCoordinateLift p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_iff_coeff_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem map_eval_nested_mv_polynomial {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (eval_nested_mv_polynomial c x P) =
      eval_nested_mv_polynomial (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (eval_nested_mv_polynomial c x) =
      eval_nested_mv_polynomial (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_nested_mv_polynomial]
    · intro v
      cases v <;> simp [eval_nested_mv_polynomial]
  exact RingHom.congr_fun h P

private theorem truncate_nested_eval_congr {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (eval_nested_mv_polynomial c x P) = WittVector.truncate n (eval_nested_mv_polynomial c x' P) := by
  have e : (WittVector.truncate n).comp (eval_nested_mv_polynomial c x) =
      (WittVector.truncate n).comp (eval_nested_mv_polynomial c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_nested_mv_polynomial]
    · intro v
      cases v <;> simp [eval_nested_mv_polynomial, h]
  exact RingHom.congr_fun e P

private theorem witt_truncation_congr_1 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (h_diff_20 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h_diff_20]

private theorem witt_map_algebra_map {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem witt_map_nested_eval {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [map_eval_nested_mv_polynomial]
  simp only [witt_map_algebra_map]

private theorem nested_eval_zero_coeff {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : eval_polynomial_mv_polynomial c x 0 a = eval_nested_mv_polynomial c x (a.coeff 0) := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem ev_eq_of_truncate_eq {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : WittCoordinateLift p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : Pol_101 K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : RelationTerm dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem eval_frobenius_scaling {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : WittCoordinateLift p ι B) (Q : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, WittCoordinateLift.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem ev_variable {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : WittCoordinateLift p ι S) (v : RelationTerm dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem eval_elimination_coordinate {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : Pol_101 K dep) :
    ev K dep (exists_universal_support_polynomial p dep K) Q = Q := by
  have h : (fun v : RelationTerm dep => (exists_universal_support_polynomial p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_nested_witt_evaluation {γ ι : Type} (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) x : _ →+* S)
        (eval_nested_mv_polynomial
          (fun g => WittVector.map
            (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)) (c g))
          (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) P)) := by
  rw [witt_map_nested_eval]
  apply truncate_nested_eval_congr
  intro l
  rw [truncate_eq_iff_coeff_eq]
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (ev_variable (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem map_witt_coordinate_expression_1 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : WittCoordinateLift p ι A) (Z : φ → WittCoordinateLift p ζ A) (β : φ → WittVector p A) :
    WittCoordinateLift.map g (extended_witt_coordinate_lift x Z β) =
      extended_witt_coordinate_lift (WittCoordinateLift.map g x) (fun f => WittCoordinateLift.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem invariant_family_over_algebraic_closure {γ σ ν ζ φ : Type} (ℬ : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S),
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω)
      (x₀ : WittCoordinateLift p (σ ⊕ ν) Ω) (Z₀ : φ → WittCoordinateLift p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        eval_polynomial_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        eval_polynomial_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (extended_witt_coordinate_lift x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
          (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → WittCoordinateLift p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)
          (eval_nested_mv_polynomial c' x ℬ.D).coeff 0 ≠ 0 → eval_polynomial_mv_polynomial c' x Θ ℬ.W = 0 →
          (∀ f i, eval_nested_mv_polynomial c' x ℬ.D * Z f i = eval_polynomial_mv_polynomial c' x Θ (ℬ.z f i)) →
          (∀ f, eval_nested_mv_polynomial c' x ℬ.D * β f = eval_polynomial_mv_polynomial c' x Θ (ℬ.β f)) →
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (extended_witt_coordinate_lift x Z β) G = 0 := by
  classical
  obtain ⟨matrix_relation_complexity_bound, hdU⟩ : ∃ d : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n),
      (eval_nested_mv_polynomial
        (fun g => WittVector.map
          (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n)) (c g))
        (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S),
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x ℬ.D).coeff 0 =
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x matrix_relation_complexity_bound := by
    intro S _ _ x
    rw [truncate_eq_iff_coeff_eq.1 (truncate_nested_witt_evaluation n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : matrix_relation_complexity_bound = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have ten_101 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away matrix_relation_complexity_bound) := IsLocalization.isDomain_localization ten_101
  have : CharP (Localization.Away matrix_relation_complexity_bound) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound)).injective p
  let i₀ := IsScalarTower.toAlgHom (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n)
    (Localization.Away matrix_relation_complexity_bound)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away matrix_relation_complexity_bound) ten_101
  let x₀ : WittCoordinateLift p (σ ⊕ ν) (Localization.Away matrix_relation_complexity_bound) :=
    WittCoordinateLift.map (i₀ : _ →+* _) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
  let c₀ := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound)) (c g)
  have h_loc_9789 : (eval_nested_mv_polynomial c₀ x₀ ℬ.D).coeff 0 = i₀ matrix_relation_complexity_bound := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_map_nested_eval i₀ c (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ matrix_relation_complexity_bound) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away matrix_relation_complexity_bound) matrix_relation_complexity_bound
  let u := WittVector.mkUnit (a := hu.unit) (A := eval_nested_mv_polynomial c₀ x₀ ℬ.D)
    (by rw [h_loc_9789, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away matrix_relation_complexity_bound)) = eval_nested_mv_polynomial c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → WittCoordinateLift p ζ (Localization.Away matrix_relation_complexity_bound) := fun f i =>
    ↑u⁻¹ * eval_nested_mv_polynomial c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away matrix_relation_complexity_bound) := fun f =>
    ↑u⁻¹ * eval_nested_mv_polynomial c₀ x₀ ((ℬ.β f).coeff 0)
  have h_le_8020 : ∀ f i, eval_nested_mv_polynomial c₀ x₀ ℬ.D * Z₀ f i = eval_nested_mv_polynomial c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, eval_nested_mv_polynomial c₀ x₀ ℬ.D * β₀ f = eval_nested_mv_polynomial c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away matrix_relation_complexity_bound))
  let ι₀ : Localization.Away matrix_relation_complexity_bound →+* Ω₀ := (algebraMap (FractionRing (Localization.Away matrix_relation_complexity_bound)) Ω₀).comp
    (algebraMap (Localization.Away matrix_relation_complexity_bound) (FractionRing (Localization.Away matrix_relation_complexity_bound)))
  have h_inj_177 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away matrix_relation_complexity_bound)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away matrix_relation_complexity_bound) (FractionRing (Localization.Away matrix_relation_complexity_bound)))
  let alg : Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω₀ :=
    (ι₀.comp (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound))).toAlgebra
  let j₀ : Localization.Away matrix_relation_complexity_bound →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have degree_budget : Function.Injective j₀ := h_inj_177
  have h_loc_8598 : ∀ P, eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω₀) (c g))
      (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (eval_nested_mv_polynomial c₀ x₀ P) :=
    fun P => (witt_map_nested_eval j₀ c x₀ P).symm
  have exi_115 : ∀ Q, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [eval_frobenius_scaling]
    change j₀ (ev _ _ (WittCoordinateLift.map (i₀ : _ →+* _) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))) Q) = _
    rw [eval_frobenius_scaling, eval_elimination_coordinate]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀,
    fun f => WittCoordinateLift.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (degree_budget ((exi_115 a).symm.trans (hab.trans (exi_115 b))))
  · rw [h_loc_8598, WittVector.map_coeff, h_loc_9789]
    intro h
    exact hu.ne_zero (degree_budget (h.trans (map_zero j₀).symm))
  · intro f i
    rw [nested_eval_zero_coeff, h_loc_8598, h_loc_8598, ← h_le_8020 f i, map_mul]
    rfl
  · intro f
    rw [nested_eval_zero_coeff, h_loc_8598, h_loc_8598, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (extended_witt_coordinate_lift x₀ Z₀ β₀) G = 0 := by
    apply degree_budget
    rw [map_zero, ← eval_frobenius_scaling, map_witt_coordinate_expression_1]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD h_arg_14598 int_109 hβ
  have hΘ : Θ = 0 := by rwa [hW, eval_polynomial_mv_polynomial, Polynomial.eval₂_X] at h_arg_14598
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  let h_loc_2821 := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x
  have hφ : h_loc_2821 matrix_relation_complexity_bound ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away matrix_relation_complexity_bound →+* S :=
    IsLocalization.lift (M := Submonoid.powers matrix_relation_complexity_bound) (g := (h_loc_2821 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away matrix_relation_complexity_bound) a) = h_loc_2821 a := fun a =>
    IsLocalization.lift_eq _ a
  have h_loc_9247 : ∀ r, ψ (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound) r) =
      algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n),
      hψ]
    exact h_loc_2821.commutes r
  let h_loc_16786 : Localization.Away matrix_relation_complexity_bound →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] S := { ψ with commutes' := h_loc_9247 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (WittCoordinateLift.map (h_loc_16786 : _ →+* S) x₀ l) := by
    intro l
    rw [truncate_eq_iff_coeff_eq]
    intro j hj
    have hu : (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [exists_universal_support_polynomial, hj]
    change _ = h_loc_16786 (i₀ ((exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_variable (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h_mem_1026 : ∀ P, eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g))
      (WittCoordinateLift.map (h_loc_16786 : _ →+* S) x₀) P = WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ P) :=
    fun P => (witt_map_nested_eval h_loc_16786 c x₀ P).symm
  have trace_bound_of_entry_bounds : ∀ P, WittVector.truncate n
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ P)) := by
    intro P
    rw [← h_mem_1026]
    exact truncate_nested_eval_congr n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (h_loc_16786 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ ℬ.D) *
        WittVector.map (h_loc_16786 : _ →+* S) (Z₀ f i) =
        WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, h_le_8020 f i]
    exact witt_truncation_congr_1 n hD (trace_bound_of_entry_bounds ℬ.D) (trace_bound_of_entry_bounds _) ((int_109 f i).trans (nested_eval_zero_coeff _ _ _)) h'
  have h_loc_5999 : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (h_loc_16786 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ ℬ.D) *
        WittVector.map (h_loc_16786 : _ →+* S) (β₀ f) =
        WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact witt_truncation_congr_1 n hD (trace_bound_of_entry_bounds ℬ.D) (trace_bound_of_entry_bounds _) ((hβ f).trans (nested_eval_zero_coeff _ _ _)) h'
  have e := congrArg h_loc_16786 hE
  rw [map_zero, ← eval_frobenius_scaling, map_witt_coordinate_expression_1] at e
  rw [← e]
  refine ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact truncate_eq_iff_coeff_eq.1 (hx l) j hj
  · exact truncate_eq_iff_coeff_eq.1 (hZS f i) j hj
  · exact truncate_eq_iff_coeff_eq.1 (h_loc_5999 f) j hj

end w_arith.IndependentTriple
