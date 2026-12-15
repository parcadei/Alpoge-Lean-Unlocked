module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.PolynomialBranchSpec_M93171
public import P.PolynomialBranchSpec_M45214
public import P.WittValuationCriterion_M71302

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2 PrimePowerElimination

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_polynomial_eval_comp (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) :
    witt_polynomial_eval_hom x ρ (q.comp r) = (q.map (witt_eval_hom x)).eval (witt_polynomial_eval_hom x ρ r) := by
  simp [witt_polynomial_eval_hom, Polynomial.map_comp, Polynomial.eval_comp]

private theorem witt_polynomial_eval_aeval (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    witt_polynomial_eval_hom x ρ (aeval f G) = aeval (fun v => witt_polynomial_eval_hom x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem eval_frame_eq_eval_lift (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    witt_polynomial_eval_hom x ρ (aeval (frame_rank_coordinates c) G) = aeval (lift_witt_coordinates c x ρ) G :=
  witt_polynomial_eval_aeval x ρ _ G

private theorem witt_coeff_zero_eval (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem witt_branch_weight_estimate (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      weighted_coeff ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) :
    (witt_eval_hom x (weighted_coeff (branch_polynomial c) d' h)).coeff 0 = ∏ σ, (witt_polynomial_eval_hom x (ρ σ) h).coeff 0 := by
  rw [map_weighted_coeff _ (polynomial_branch_spec c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem witt_denominator_units (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial)) (E : indexed_int_mv_polynomial 𝒞 d₀ d')
    (hE : aeval x (transform_polynomial E) = 0) : witt_eval_hom x E = 0 := by
  obtain ⟨u, hu, he⟩ := witt_unit_power_factor x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem witt_eval_coeff_zero_ne_zero (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxiliary_number_field_polynomial))
    (E : indexed_int_mv_polynomial 𝒞 d₀ d') (hE : (aeval x (transform_polynomial E)).coeff 0 ≠ 0) :
    (witt_eval_hom x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := witt_unit_power_factor x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem eval_witt_variable_2 [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (l : number_field_polynomial_2 𝒞 d₀ d') :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d') x (disjoint_average_norm_dist_bounds p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (exists_universal_support_polynomial p (finite_ball_iteration_bound 𝒞 d₀ d') (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 =
      X ⟨(l, 0), by simp [finite_ball_iteration_bound]⟩ := by
    simp [exists_universal_support_polynomial, finite_ball_iteration_bound]
  have hx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d') x (X ⟨(l, 0), by simp [finite_ball_iteration_bound]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [disjoint_average_norm_dist_bounds, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [finite_ball_iteration_bound]

private theorem witt_eval_den (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (c : Bool) :
    witt_eval_hom x (X (den c)) = x (den c) := by
  cases c <;> simp [witt_eval_hom, polynomial_witt_coordinate, den, has_boolean_tag, is_right_left_right]

private theorem witt_theta_parameter_unit {S : Type} [Field S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x auxiliary_number_field_polynomial).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (transform_polynomial (weighted_coeff (branch_polynomial c) d'
      ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp (branch_polynomial_1 c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (transform_polynomial (weighted_coeff (branch_polynomial c) d' (binary_choice_poly c)))).coeff 0 ≠ 0) ∧
    (aeval x (transform_polynomial (weighted_coeff (branch_polynomial true) d'
      (aeval (frame_rank_coordinates true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (transform_polynomial coefficient_field_extension)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [theta_parameter_polynomial, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, h_loc_9617⟩, h_loc_2815⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ h_loc_9617 h_loc_2815 hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, h_loc_9617],
    fun c => by cases c; exacts [hGf, h_loc_2815], hΔ, hN⟩

private theorem witt_eval_atlas_polynomial [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    eval_witt_coordinate_1 g a b a₀ c P x ρ =
      (witt_polynomial_eval_hom x ρ ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp (branch_polynomial_1 c))).coeff 0 ^ (p * g * a) *
        (∑ f, (witt_polynomial_eval_hom x ρ (extension_polynomial_1 c f)).coeff 0 ^ p *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (lift_witt_coordinates c x ρ) (P f)) ^ a *
        ((lift_witt_coordinates c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [eval_witt_coordinate_1, witt_polynomial_eval_comp]
  rfl

private theorem witt_eval_of_vanishing (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (nonvanishing_on_closed_ball_of_frequently : ∀ i, witt_eval_hom x (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval r = 0) :
    ∑ f, witt_polynomial_eval_hom x r (extension_polynomial_1 c f) * aeval (lift_witt_coordinates c x r) (𝒞.W f) ^ g =
      witt_polynomial_eval_hom x r (binary_choice_poly c) ^ g := by
  have h := witt_eval_eq_zero_of_branch_root x c _ r (fun k => nonvanishing_on_closed_ball_of_frequently (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, eval_frame_eq_eval_lift]

private theorem weighted_power_identity {K : Type*} [Field K] {p a b g e k₁ wp transport_cartan_weight : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + transport_cartan_weight = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ transport_cartan_weight) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + transport_cartan_weight)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + transport_cartan_weight * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem witt_coordinate_map_compatibility {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) T]
    (φ : S →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] T) (x : WittCoordinateLift p ι S) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem aeval_witt_vector_map {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem cone_polynomial_comparison_of_split (hsplit : intermediate_field_condition_2) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth} (hP : 𝒞.cone_polynomial_condition p g e b P)
    {R R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')}
    (hR : local_atlas_condition_1 p g a b a' a₀ true P R) (hR' : local_atlas_condition_1 p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (h_loc_8005 : ∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 1)) * R) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := witt_theta_parameter_unit x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have h_loc_5256 :
      ∀ c i, witt_eval_hom x (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => witt_denominator_units x hu₁ hu₂ hu₃ _ (h_loc_8005 (Sum.inl (c, i)))
  have h_loc_4251 :
      ∀ i, witt_eval_hom x (indexed_coefficient_vector (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => witt_denominator_units x hu₁ hu₂ hu₃ _ (h_loc_8005 (Sum.inr (Sum.inl i)))
  have h_loc_5752 :
      x (exists_alg_closed_valuation_extension 0) * witt_eval_hom x (auxiliary_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (exists_alg_closed_valuation_extension 1) *
          witt_eval_hom x (extension_coefficient (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := witt_eval_eq_unit_mul x hu₁ hu₂ hu₃
      (auxiliary_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (extension_coefficient g e a a')
    have h := h_loc_8005 (Sum.inr (Sum.inr 0))
    simp only [cone_variable_substitution, coordinate_minor_polynomial, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, h_le_6664⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have scaled_root_bound : ∀ σ,
      ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set h_loc_16305 : Fin d' → WittVector p S := fun σ => witt_polynomial_eval_hom x (ρ σ) extension_polynomial
  set lam : Fin d' → WittVector p S := fun σ => witt_polynomial_eval_hom x (ρ σ) extension_polynomial_2
  have h_loc_1602 : ∀ σ,
      ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (witt_eval_hom x)).eval (h_loc_16305 σ) =
        0 := by
    intro σ
    have h := witt_eval_eq_zero_of_branch_root x true _ (ρ σ) (fun k => h_loc_4251 (Sum.inl k)) (scaled_root_bound σ)
    rwa [witt_polynomial_eval_comp] at h
  have hinv : ∀ σ,
      ((extension_polynomial_3 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (witt_eval_hom x)).eval (h_loc_16305 σ) =
        ρ σ := by
    intro σ
    have h := witt_eval_eq_zero_of_branch_root x true _ (ρ σ) (fun k => h_loc_4251 (Sum.inr (Sum.inl k))) (scaled_root_bound σ)
    rw [map_sub, witt_polynomial_eval_comp, sub_eq_zero] at h
    rw [h]
    simp [witt_polynomial_eval_hom]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ σ, lift_witt_coordinates false x (h_loc_16305 σ) =
      fun v => lam σ ^ 𝒞.weighted_norm_mul_le v * lift_witt_coordinates true x (ρ σ) v := by
    intro σ
    funext v
    have h := witt_eval_eq_zero_of_branch_root x true _ (ρ σ) (fun k => h_loc_4251 (Sum.inr (Sum.inr (v, k)))) (scaled_root_bound σ)
    rw [map_sub, witt_polynomial_eval_comp, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have h_inj_67 : Function.Injective fun σ => (h_loc_16305 σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, witt_coeff_zero_eval, witt_coeff_zero_eval, hστ]
  have h_inj_99 : Function.Injective h_loc_16305 := fun σ τ h => h_inj_67 (by simp only [h])
  have hms := multiset_eq_of_root_conditions ρ' h_loc_16305 h_inj_99 (fun σ => by rw [← hc']; exact h_loc_1602 σ)
  have height_bound_prod : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (h_loc_16305 σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have h_mem_621 : (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (witt_eval_hom x) =
      ∏ σ, (Polynomial.X - Polynomial.C (h_loc_16305 σ)) := by
    rw [hc']
    exact height_bound_prod fun r => Polynomial.X - Polynomial.C r
  have h_loc_18228 : ∀ h : Polynomial (WittVector p S),
      weighted_coeff ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (witt_eval_hom x)) d' h =
        ∏ σ, h.eval (h_loc_16305 σ) := fun h => by
    rw [h_le_6664 h]
    exact height_bound_prod fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        weighted_coeff ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')),
        (aeval x (transform_polynomial (weighted_coeff (branch_polynomial c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (witt_polynomial_eval_hom x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := witt_eval_coeff_zero_ne_zero x hu₁ hu₂ hu₃ _ hE
    rw [witt_branch_weight_estimate x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have h_ne_zero_631 : ∀ σ, (witt_polynomial_eval_hom x (ρ σ) (binary_choice_poly true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have h_le_3485 : ∀ σ, (witt_polynomial_eval_hom x (h_loc_16305 σ) (binary_choice_poly false)).coeff 0 ≠ 0 :=
    hroots false h_loc_16305 h_loc_18228 _ (hG false)
  have hDs : ∀ σ, (witt_polynomial_eval_hom x (h_loc_16305 σ)
      ((Polynomial.derivative (bool_indexed_auxiliary_polynomial false)).comp (branch_polynomial_1 false))).coeff 0 ≠ 0 :=
    hroots false h_loc_16305 h_loc_18228 _ (hD false)
  have hlo_136 : Submodule.span _ (𝒞.defining_polynomials : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.DifferentialGenericPoint (lift_witt_coordinates true x (ρ σ)) := by
    intro σ
    refine ⟨fun G h_mem_1697 => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (lift_witt_coordinates true x (ρ σ))).toRingHom := by
        rw [← hlo_136]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := witt_eval_eq_zero_of_branch_root x true _ (ρ σ)
          (fun k => h_loc_5256 true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (scaled_root_bound σ)
        rw [eval_frame_eq_eval_lift] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle h_mem_1697)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [eval_frame_eq_eval_lift] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (degree_index_weight (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (degree_index_weight (𝒞 := 𝒞) g e a)
    have h2 : degree_index_weight (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.weighted_norm_mul_le (Sum.inl a₀) = 1 := rfl
  have h_loc_6437 : ∀ σ, eval_witt_coordinate_1 g a b a₀ false P x (h_loc_16305 σ) *
      (((witt_polynomial_eval_hom x (ρ σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial true)).comp
        (branch_polynomial_1 true))).coeff 0 *
        (witt_polynomial_eval_hom x (ρ σ) (binary_choice_poly true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat) ^ p =
      eval_witt_coordinate_1 g a b a₀ true P x (ρ σ) *
      (((witt_polynomial_eval_hom x (h_loc_16305 σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial false)).comp
        (branch_polynomial_1 false))).coeff 0 *
        (witt_polynomial_eval_hom x (h_loc_16305 σ) (binary_choice_poly false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := witt_cone_comparison hP (lift_witt_coordinates true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => witt_polynomial_eval_hom x (ρ σ) (extension_polynomial_1 true f))
      (fun f => witt_polynomial_eval_hom x (h_loc_16305 σ) (extension_polynomial_1 false f))
      (witt_polynomial_eval_hom x (ρ σ) (binary_choice_poly true)) (witt_polynomial_eval_hom x (h_loc_16305 σ) (binary_choice_poly false)) (h_ne_zero_631 σ)
      (witt_eval_of_vanishing x g true (h_loc_5256 true) (ρ σ) (scaled_root_bound σ))
      (by rw [← exists_ad_nilpotent_eigenvector_of_row_pairings σ]; exact witt_eval_of_vanishing x g false (h_loc_5256 false) (h_loc_16305 σ) (h_loc_1602 σ))
    rw [witt_eval_atlas_polynomial, witt_eval_atlas_polynomial, exists_ad_nilpotent_eigenvector_of_row_pairings σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact weighted_power_identity hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        weighted_coeff ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (witt_eval_hom x (indexed_number_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((witt_polynomial_eval_hom x (r σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp
          (branch_polynomial_1 c))).coeff 0 *
          (witt_polynomial_eval_hom x (r σ) (binary_choice_poly c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [indexed_number_field_extension, witt_branch_weight_estimate x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (witt_eval_hom x (coefficient_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := witt_branch_weight_estimate x true ρ hnorm _
  have h_loc_20711 :
      (witt_eval_hom x (extension_coefficient (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((witt_polynomial_eval_hom x (ρ σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial true)).comp
          (branch_polynomial_1 true))).coeff 0 * (witt_polynomial_eval_hom x (ρ σ) (binary_choice_poly true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← witt_eval_den x true]
    simp only [extension_coefficient, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have h_loc_2886 :
      (witt_eval_hom x (auxiliary_field_extension (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((witt_polynomial_eval_hom x (h_loc_16305 σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial false)).comp
          (branch_polynomial_1 false))).coeff 0 *
            (witt_polynomial_eval_hom x (h_loc_16305 σ) (binary_choice_poly false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false h_loc_16305 h_loc_18228, ← witt_eval_den x false]
    simp only [auxiliary_field_extension, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have mat_106 := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) h_loc_5752
  simp only [WittVector.mul_coeff_zero, h_loc_20711, h_loc_2886] at mat_106
  have hlo_102 : (∏ σ, eval_witt_coordinate_1 g a b a₀ false P x (h_loc_16305 σ)) *
      (∏ σ, ((witt_polynomial_eval_hom x (ρ σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial true)).comp
        (branch_polynomial_1 true))).coeff 0 *
          (witt_polynomial_eval_hom x (ρ σ) (binary_choice_poly true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, eval_witt_coordinate_1 g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((witt_polynomial_eval_hom x (h_loc_16305 σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial false)).comp
        (branch_polynomial_1 false))).coeff 0 *
          (witt_polynomial_eval_hom x (h_loc_16305 σ) (binary_choice_poly false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => h_loc_6437 σ
  rw [map_mul, map_mul, eval_witt_variable_2, eval_witt_variable_2,
    hR.2.2 S x ρ (fun i => h_loc_8005 (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x h_loc_16305 (fun i => h_loc_8005 (Sum.inl (false, i))) (Ne.isUnit hn₂) h_mem_621]
  have h_loc_5445 : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((witt_polynomial_eval_hom x (h_loc_16305 σ) ((Polynomial.derivative (bool_indexed_auxiliary_polynomial false)).comp
          (branch_polynomial_1 false))).coeff 0 *
            (witt_polynomial_eval_hom x (h_loc_16305 σ) (binary_choice_poly false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (h_le_3485 σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ h_loc_5445
  linear_combination (-((x (exists_alg_closed_valuation_extension 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * hlo_102 -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, eval_witt_coordinate_1 g a b a₀ false P x (h_loc_16305 σ)) * mat_106

public theorem prime_field_polynomial_criterion_2 : skolem_sign_condition_3 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α p _ hab P hP R R' hR hR' S _ _ x h_loc_8005 hunit
  let φ : S →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (PrimeLocalAnalysis.padic_matrix_set_transform p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := cone_polynomial_comparison_of_split (intermediate_field_extension_property_holds witt_valuation_criterion) hab hP hR
    hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [aeval_witt_vector_map, h_loc_8005 i, map_zero])
    (by rw [aeval_witt_vector_map, WittVector.map_coeff]; exact hunit.map φ)
  rw [witt_coordinate_map_compatibility, witt_coordinate_map_compatibility] at key
  exact hφ key

end w_arith.AbelianHeights_1
