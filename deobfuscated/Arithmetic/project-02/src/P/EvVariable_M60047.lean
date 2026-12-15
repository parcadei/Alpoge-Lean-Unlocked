module
public import P.WeightedNormMulLe_M44174

@[expose] public section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2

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

private theorem map_eval_nested_mv_polynomial {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : γ → WittVector p A)
    (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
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
    {x x' : ι → WittVector p S} (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (eval_nested_mv_polynomial c x P) = WittVector.truncate n (eval_nested_mv_polynomial c x' P) := by
  have e : (WittVector.truncate n).comp (eval_nested_mv_polynomial c x) = (WittVector.truncate n).comp (eval_nested_mv_polynomial c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_nested_mv_polynomial]
    · intro v
      cases v <;> simp [eval_nested_mv_polynomial, h]
  exact RingHom.congr_fun e P

private theorem witt_truncation_congr_1 {S : Type} [Field S] [CharP S p] (n : ℕ) {d d' a a' b b' : WittVector p S}
    (hd : d.coeff 0 ≠ 0) (h_diff_20 : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, h_diff_20]

private theorem witt_map_algebra_map {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) = WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem witt_map_nested_eval {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (c : γ → WittVector p K) (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap K C) (c g)) (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [map_eval_nested_mv_polynomial]
  simp only [witt_map_algebra_map]

private theorem nested_eval_zero_coeff {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : eval_polynomial_mv_polynomial c x 0 a = eval_nested_mv_polynomial c x (a.coeff 0) := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_at_zero]

private theorem ev_eq_of_truncate_eq {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) {z z' : WittCoordinateLift p ι S}
    (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : Pol_101 K dep) : ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : RelationTerm dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem eval_frobenius_scaling {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (dep : ι → ℕ) (f : B →ₐ[K] C) (z : WittCoordinateLift p ι B) (Q : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, WittCoordinateLift.map, WittVector.map_coeff]

private theorem ev_variable {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : WittCoordinateLift p ι S) (v : RelationTerm dep) :
    ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

private theorem eval_elimination_coordinate {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : Pol_101 K dep) : ev K dep (exists_universal_support_polynomial p dep K) Q = Q := by
  have h : (fun v : RelationTerm dep => (exists_universal_support_polynomial p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [exists_universal_support_polynomial, v.2]
    try rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_nested_witt_evaluation {γ ι : Type} (n : ℕ) (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) {S : Type}
    [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) x : _ →+* S)
        (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)) (c g))
          (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) P)) := by
  rw [witt_map_nested_eval]
  apply truncate_nested_eval_congr
  intro l
  rw [truncate_eq_iff_coeff_eq]
  intro j hj
  simp [WittVector.map_coeff, exists_universal_support_polynomial, hj]
  exact (ev_variable (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem augmented_substitution : FieldTuple := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨matrix_relation_complexity_bound, hdU⟩ : ∃ d : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n),
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n)) (c g))
        (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S),
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x matrix_relation_complexity_bound := by
    intro S _ _ x
    rw [truncate_eq_iff_coeff_eq.1 (truncate_nested_witt_evaluation n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  have hΘ : ∀ (S : Type) [CommRing S] (c' : γ → WittVector p S) (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S),
      eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 → Θ = 0 := by
    intro S _ c' x Θ h
    rwa [hW, eval_polynomial_mv_polynomial, Polynomial.eval₂_X] at h
  by_cases h0 : matrix_relation_complexity_bound = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro S _ _ _ x Θ β Z
    dsimp only
    intro hD
    exact absurd (by rw [hD0 S x, h0, map_zero]) hD
  have ten_101 := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  haveI : IsDomain (Localization.Away matrix_relation_complexity_bound) := IsLocalization.isDomain_localization ten_101
  haveI : CharP (Localization.Away matrix_relation_complexity_bound) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound)).injective p
  let i₀ := IsScalarTower.toAlgHom (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n) (Localization.Away matrix_relation_complexity_bound)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using IsLocalization.injective (Localization.Away matrix_relation_complexity_bound) ten_101
  let x₀ : WittCoordinateLift p (σ ⊕ ν) (Localization.Away matrix_relation_complexity_bound) := WittCoordinateLift.map (i₀ : _ →+* _) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
  let c₀ := fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound)) (c g)
  have h_loc_9789 : (eval_nested_mv_polynomial c₀ x₀ 𝒜.D).coeff 0 = i₀ matrix_relation_complexity_bound := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_map_nested_eval i₀ c (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ matrix_relation_complexity_bound) := by
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away matrix_relation_complexity_bound) matrix_relation_complexity_bound
  let u := WittVector.mkUnit (a := hu.unit) (A := eval_nested_mv_polynomial c₀ x₀ 𝒜.D) (by rw [h_loc_9789, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away matrix_relation_complexity_bound)) = eval_nested_mv_polynomial c₀ x₀ 𝒜.D := WittVector.coe_mkUnit _
  let Z₀ : WittCoordinateLift p ζ (Localization.Away matrix_relation_complexity_bound) := fun i => ↑u⁻¹ * eval_nested_mv_polynomial c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away matrix_relation_complexity_bound) := ↑u⁻¹ * eval_nested_mv_polynomial c₀ x₀ ((𝒜.β f).coeff 0)
  have h_le_8020 : ∀ i, eval_nested_mv_polynomial c₀ x₀ 𝒜.D * Z₀ i = eval_nested_mv_polynomial c₀ x₀ ((𝒜.z f i).coeff 0) := fun i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : eval_nested_mv_polynomial c₀ x₀ 𝒜.D * β₀ = eval_nested_mv_polynomial c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away matrix_relation_complexity_bound))
  let ι₀ : Localization.Away matrix_relation_complexity_bound →+* Ω₀ := (algebraMap (FractionRing (Localization.Away matrix_relation_complexity_bound)) Ω₀).comp
    (algebraMap (Localization.Away matrix_relation_complexity_bound) (FractionRing (Localization.Away matrix_relation_complexity_bound)))
  have h_inj_177 : Function.Injective ι₀ := (algebraMap (FractionRing (Localization.Away matrix_relation_complexity_bound)) Ω₀).injective.comp
    (IsFractionRing.injective (Localization.Away matrix_relation_complexity_bound) (FractionRing (Localization.Away matrix_relation_complexity_bound)))
  letI alg : Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω₀ := (ι₀.comp (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound))).toAlgebra
  let j₀ : Localization.Away matrix_relation_complexity_bound →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have degree_budget : Function.Injective j₀ := h_inj_177
  have h_loc_8598 : ∀ P, eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω₀) (c g))
      (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (eval_nested_mv_polynomial c₀ x₀ P) :=
    fun P => (witt_map_nested_eval j₀ c x₀ P).symm
  have exi_115 : ∀ Q, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    intro Q
    rw [eval_frobenius_scaling]
    show j₀ (ev _ _ (WittCoordinateLift.map (i₀ : _ →+* _) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))) Q) = _
    rw [eval_frobenius_scaling, eval_elimination_coordinate]
  have hinj : Function.Injective (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (degree_budget ((exi_115 a).symm.trans (hab.trans (exi_115 b))))
  have h_loc_21174 : (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω₀) (c g)) (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀)
      𝒜.D).coeff 0 ≠ 0 := by
    rw [h_loc_8598, WittVector.map_coeff, h_loc_9789]
    intro h
    exact hu.ne_zero (degree_budget (h.trans (map_zero j₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (WittCoordinateLift.map (j₀ : _ →+* Ω₀) x₀) (WittVector.map (j₀ : _ →+* Ω₀) β₀)
    (WittCoordinateLift.map (j₀ : _ →+* Ω₀) Z₀) hinj h_loc_21174
    (fun i => by (rw [nested_eval_zero_coeff, h_loc_8598, h_loc_8598, ← h_le_8020 i, map_mul]) <;> rfl)
    (by (rw [nested_eval_zero_coeff, h_loc_8598, h_loc_8598, ← hβ₀, ← map_mul]) <;> rfl)
  unfold witt_evaluation_submodule at hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ζ => n) Z₀ R := by
    apply degree_budget
    have e₁ := eval_frobenius_scaling (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := eval_frobenius_scaling (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, ?_⟩
  intro S _ _ _ x Θ β Z
  dsimp only
  intro hD h_arg_14598 int_109 hβ
  obtain rfl := hΘ S _ x Θ h_arg_14598
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  let h_loc_2821 := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x
  have hφ : h_loc_2821 matrix_relation_complexity_bound ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away matrix_relation_complexity_bound →+* S := IsLocalization.lift (M := Submonoid.powers matrix_relation_complexity_bound) (g := (h_loc_2821 : _ →+* S))
    fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away matrix_relation_complexity_bound) a) = h_loc_2821 a := fun a => IsLocalization.lift_eq _ a
  have h_loc_9247 : ∀ r, ψ (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Localization.Away matrix_relation_complexity_bound) r) = algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n), hψ]
    exact h_loc_2821.commutes r
  let h_loc_16786 : Localization.Away matrix_relation_complexity_bound →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] S := { ψ with commutes' := h_loc_9247 }
  have hx : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (WittCoordinateLift.map (h_loc_16786 : _ →+* S) x₀ l) := by
    intro l
    rw [truncate_eq_iff_coeff_eq]
    intro j hj
    have hu : (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [exists_universal_support_polynomial, hj]
    show _ = h_loc_16786 (i₀ ((exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_variable (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h_mem_1026 : ∀ P, eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g))
      (WittCoordinateLift.map (h_loc_16786 : _ →+* S) x₀) P = WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ P) :=
    fun P => (witt_map_nested_eval h_loc_16786 c x₀ P).symm
  have trace_bound_of_entry_bounds : ∀ P, WittVector.truncate n (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ P)) := by
    intro P
    rw [← h_mem_1026]
    exact truncate_nested_eval_congr n _ hx P
  have hZS : ∀ i, WittVector.truncate n (Z i) = WittVector.truncate n (WittVector.map (h_loc_16786 : _ →+* S) (Z₀ i)) := by
    intro i
    have h' : WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ 𝒜.D) * WittVector.map (h_loc_16786 : _ →+* S) (Z₀ i) =
        WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ ((𝒜.z f i).coeff 0)) := by
      rw [← map_mul, h_le_8020 i]
    exact witt_truncation_congr_1 n hD (trace_bound_of_entry_bounds 𝒜.D) (trace_bound_of_entry_bounds _) ((int_109 i).trans (nested_eval_zero_coeff _ _ _)) h'
  have h_loc_5999 : WittVector.truncate n β = WittVector.truncate n (WittVector.map (h_loc_16786 : _ →+* S) β₀) := by
    have h' : WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ 𝒜.D) * WittVector.map (h_loc_16786 : _ →+* S) β₀ =
        WittVector.map (h_loc_16786 : _ →+* S) (eval_nested_mv_polynomial c₀ x₀ ((𝒜.β f).coeff 0)) := by
      rw [← map_mul, hβ₀]
    exact witt_truncation_congr_1 n hD (trace_bound_of_entry_bounds 𝒜.D) (trace_bound_of_entry_bounds _) (hβ.trans (nested_eval_zero_coeff _ _ _)) h'
  have e := congrArg h_loc_16786 hE
  rw [map_mul, map_pow, ← eval_frobenius_scaling (fun _ : σ => n) h_loc_16786, ← eval_frobenius_scaling (fun _ : ζ => n) h_loc_16786] at e
  rw [truncate_eq_iff_coeff_eq.1 h_loc_5999 0 hn,
    ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l j hj => truncate_eq_iff_coeff_eq.1 (hx (.inl l)) j hj),
    ev_eq_of_truncate_eq (K := PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i j hj => truncate_eq_iff_coeff_eq.1 (hZS i) j hj)]
  exact e

end w_arith.V.SeparatingFormFamily
