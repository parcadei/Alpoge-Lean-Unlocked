module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Height Module number_field_polynomial_2

private def JacobianSystem.extend_jacobian_system {ι : Type} [DecidableEq ι] (V : JacobianSystem ι)
    (D : MvPolynomial ι ℤ) : JacobianSystem ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  mul_right_compatibility := V.mul_right_compatibility.mul_right D

private theorem polynomial_evaluation_growth_bound {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, w_arith.derivation_finset_prod (z l) ≤ B) :
    w_arith.derivation_finset_prod (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_loc_18443
  have number_field_polynomial_4 : 1 ≤ E := Real.one_le_exp hB
  have h_loc_8389 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold w_arith.derivation_finset_prod at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_monic_17 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_loc_8389 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ number_field_polynomial_4 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_monic_17 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_1681 : 1 ≤ E ^ D := one_le_pow₀ number_field_polynomial_4
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold w_arith.derivation_finset_prod
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_loc_18443, Real.log_exp]
        ring

private theorem mul_mem_weight_filtration_add_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : Pol_101 K dep} (hF : F ∈ weight_filtration_1 p dep K ω γ) (hG : G ∈ weight_filtration_1 p dep K ω γ') :
    F * G ∈ weight_filtration_1 p dep K ω (γ + γ') := by
  classical
  rw [weight_filtration_1, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : finrank_adjoin_le_card_of_galois_labels p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : finrank_adjoin_le_card_of_galois_labels p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change finrank_adjoin_le_card_of_galois_labels p ω (m₁ + m₂) ≤ γ + γ'
  simp only [finrank_adjoin_le_card_of_galois_labels, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem mem_weight_filtration_mono_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : Pol_101 K dep} (hF : F ∈ weight_filtration_1 p dep K ω γ) : F ∈ weight_filtration_1 p dep K ω γ' := by
  rw [weight_filtration_1, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show finrank_adjoin_le_card_of_galois_labels p ω m ≤ γ from hF hm).trans h

private theorem exists_variable_eq_constant_coeff {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : RelationTerm (fun _ : ι => 2), v.1 = (l, 0) ∧
      (exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0 = (X v : Pol_101 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [exists_universal_support_polynomial, WittVector.coeff_mk]⟩

private theorem lifted_variable_mem_weight_filtration_one {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) K (X l) ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, wed_100, hu⟩ := exists_variable_eq_constant_coeff (p := p) (K := K) l
  rw [disjoint_average_norm_dist_bounds, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, weight_filtration_1,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change finrank_adjoin_le_card_of_galois_labels p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), wed_100, nsmul_eq_mul]
  field_simp
  simp

private theorem mem_filtration_of_constant_weight {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : Pol_101 K dep} (hF : F ∈ weight_filtration_1 p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ weight_filtration_1 p dep K ω (c * γ) := by
  rw [weight_filtration_1, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : finrank_adjoin_le_card_of_galois_labels p 1 m ≤ γ := hF hm
  have h₂ : finrank_adjoin_le_card_of_galois_labels p ω m = c * finrank_adjoin_le_card_of_galois_labels p 1 m := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, wed_100⟩))]
    simp only [Pi.one_apply]
    ring
  change finrank_adjoin_le_card_of_galois_labels p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem aeval_integer_witt_lift {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (integer_witt_lift p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, integer_witt_lift]

private theorem witt_int_cast_coeff_zero {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem eval_witt_variable_2 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : WittCoordinateLift p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (disjoint_average_norm_dist_bounds p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, wed_100, hu⟩ := exists_variable_eq_constant_coeff (p := p) (K := K) l
  rw [disjoint_average_norm_dist_bounds, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, wed_100]

private theorem exists_polynomial_atlas {𝒞 : Cone} {g e b : ℕ} (h_loc_2874 : 𝒞.affine_chart_data g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) (PrimeLocalAnalysis.padic_matrix_set_transform p), (∀ j, 𝒞.DifferentialGenericPoint (x j)) →
        ∃ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P ∧
          ∀ j, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := h_loc_2874 d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem unit_constant_of_dvd {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : WittCoordinateLift p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem cone_substitution_bound {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (number_field_polynomial_2 𝒞 d₀ d')] (V : JacobianSystem (number_field_polynomial_2 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : intermediate_field_condition_2) (h_mem_1423 : number_field_extension_condition_145) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) (PrimeLocalAnalysis.padic_matrix_set_transform p), (∀ j, 𝒞.DifferentialGenericPoint (x j)) →
        ∃ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P ∧
          ∀ j, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P →
        ∀ c : Bool, ∃ R, local_atlas_condition_1 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
      ∀ R R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'),
        local_atlas_condition_1 p g a b a' a₀ true P R → local_atlas_condition_1 p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
          (∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 1)) * R) =
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'), local_atlas_condition_1 p g a b a' a₀ true P R →
      ∀ (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (ρ : Fin d' → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
        (∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (branch_polynomial true).map (witt_eval_hom x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (lift_witt_coordinates true x (ρ σ)) (P f) ≠ 0) →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x R ≠ 0)
    (ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : number_field_polynomial_2 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, has_left_tag true l → τ l = τ₀) (h_loc_6163 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : number_field_polynomial_2 𝒞 d₀ d' => 2),
      P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧ P ∈ weight_filtration_1 p _ _ τ (a' * τ₀) ∧
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
        (V.extend_jacobian_system (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).DifferentialGenericPoint x →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 2)) * R) := by
  classical
  set x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') (PrimeLocalAnalysis.padic_matrix_set_transform p) := integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ζ with hx
  have h_loc_8005 : ∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aeval_integer_witt_lift, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aeval_integer_witt_lift, witt_int_cast_coeff_zero, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p _).mp h)
  have h_loc_22375 : (X (den true) : indexed_int_mv_polynomial 𝒞 d₀ d') ∣
      theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold theta_parameter_polynomial
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have h_loc_18827 : transform_polynomial (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frame_rank_coordinates true) (𝒞.Δ α))) ∣ theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold theta_parameter_polynomial
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := unit_constant_of_dvd h_loc_22375 x hunit
    rwa [aeval_X] at this
  have hΔ := unit_constant_of_dvd h_loc_18827 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (PrimeLocalAnalysis.padic_matrix_set_transform p) x hunit
  have scaled_root_bound : ∀ σ, ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.DifferentialGenericPoint (lift_witt_coordinates true x (ρ σ)) := fun σ =>
    h_mem_1423 𝒞 d₀ d' g α p (PrimeLocalAnalysis.padic_matrix_set_transform p) x (ρ σ) (fun i => h_loc_8005 (Sum.inl (true, i))) hden hΔ
      (scaled_root_bound σ)
  obtain ⟨P, h_arg_14488, h_arg_3374⟩ := hp₁ p (by omega) (fun σ => lift_witt_coordinates true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P h_arg_14488 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P h_arg_14488 false
  have h_loc_23462 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 4)) * disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 3)) * R' +
    disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_weight_filtration_mono_2 (by linarith) hR.1
  · have h4 := lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_alg_closed_valuation_extension 4 : number_field_polynomial_2 𝒞 d₀ d')
    have h3 := lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_alg_closed_valuation_extension 3 : number_field_polynomial_2 𝒞 d₀ d')
    have h5 := lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_alg_closed_valuation_extension 5 : number_field_polynomial_2 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 h4 h3) hR'.1)
    · exact mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 h5 hR.1)
  · rw [mul_comm]
    exact mem_filtration_of_constant_weight hR.1 hR.2.1 hτ h_loc_6163
  · exact hp₄ p (by omega) hab' P h_arg_14488 R hR x ρ h_loc_8005 hunit hρ h_arg_3374
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have h_ne_zero_850 : aeval y V.Δ ≠ 0 := by
      intro h0
      have := unit_constant_of_dvd (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := unit_constant_of_dvd (dvd_mul_left _ V.Δ) y hu'
    have h_loc_15670 : ∀ j, aeval y (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_ne_zero_850
    have local_valuation_transfer_of_variable_family := hp₃ p (by omega) hab' P h_arg_14488 R R' hR hR' S y h_loc_15670 hUy
    have h1 := h_loc_15670 (Sum.inr (Sum.inr 1))
    have h2 := h_loc_15670 (Sum.inr (Sum.inr 2))
    simp only [cone_variable_substitution, coordinate_minor_polynomial, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_loc_21736 : (y (exists_alg_closed_valuation_extension 0)).coeff 0 = (y (exists_alg_closed_valuation_extension 2)).coeff 0 * (y (exists_alg_closed_valuation_extension 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (exists_alg_closed_valuation_extension 4)).coeff 0 * (y (exists_alg_closed_valuation_extension 1)).coeff 0 +
        (y (exists_alg_closed_valuation_extension 5)).coeff 0 * (y (exists_alg_closed_valuation_extension 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_loc_15541 : ((y (exists_alg_closed_valuation_extension 4)).coeff 0) ^ p * ((y (exists_alg_closed_valuation_extension 1)).coeff 0) ^ p +
        ((y (exists_alg_closed_valuation_extension 5)).coeff 0) ^ p * ((y (exists_alg_closed_valuation_extension 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (exists_alg_closed_valuation_extension 0)).coeff 0) ^ p =
        ((y (exists_alg_closed_valuation_extension 2)).coeff 0) ^ p * ((y (exists_alg_closed_valuation_extension 3)).coeff 0) ^ p := by
      rw [h_loc_21736, mul_pow]
    simp only [map_mul, map_add, eval_witt_variable_2] at local_valuation_transfer_of_variable_family ⊢
    linear_combination (-(ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y R)) * h_loc_15541 +
      ((y (exists_alg_closed_valuation_extension 4)).coeff 0) ^ p * local_valuation_transfer_of_variable_family +
      ((y (exists_alg_closed_valuation_extension 4)).coeff 0) ^ p * (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y R') * h0p

private theorem aeval_int_cast {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ w_arith.derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

private theorem arithmetic_product_eq_log {x : ℤ} (hx : 0 < x) : w_arith.derivation_finset_prod x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold w_arith.derivation_finset_prod
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem cone_chart_criterion (hL : padic_derivation_product_bound) (hS : power_series_lifting_condition) (hsplit : intermediate_field_condition_2)
    (hnorm : field_generation_condition_3) (local_valuation_transfer_of_variable_family : field_extension_condition_1) (hnz : eventual_witt_nonvanishing_transfer)
    (h_mem_1423 : number_field_extension_condition_145) (h_le_893 : intermediate_field_degree_condition_1) (hcone : cone_evaluation_log_height_bound)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (h_loc_2874 : 𝒞.affine_chart_data g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ BoundedProjectionData : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) → aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + BoundedProjectionData) := by
  classical
  obtain ⟨a₁, ha₁⟩ := h_le_893 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with h_arg_1638
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := local_valuation_transfer_of_variable_family 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_atlas h_loc_2874 d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, h_loc_14041, h_arg_12259⟩ := hS (number_field_polynomial_2 𝒞 d₀ d') (intermediate_number_field 𝒞 d')
    (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set subgroup_set_condition : ℝ := max C 1
  have h_le_7819 : 1 ≤ subgroup_set_condition := le_max_right _ _
  have h_le_6397 : C ≤ subgroup_set_condition := le_max_left _ _
  set V' : Fin m → JacobianSystem (number_field_polynomial_2 𝒞 d₀ d') :=
    fun s => (V s).extend_jacobian_system (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have matrix_comparison_of_local_data : 0 < k := by omega
  set η : ℝ := ε * a / (32 * subgroup_set_condition) with h_arg_1263
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (number_field_polynomial_2 𝒞 d₀ d') (V' s) k matrix_comparison_of_local_data η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * subgroup_set_condition / (ε * a) + 1 with hJ₁
  have h_loc_544 : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ h_lt_325 h_lt_1178 hd' t y hadj hrel hα ht
  have h_loc_7478 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_loc_16021 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_loc_7478.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_loc_7478.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases blo_104 : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have h_loc_1452 : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) h_loc_16021
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at blo_104
    by_contra h_arg_10105
    push Not at h_arg_10105
    have wed_100 : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / d') := by
      rw [← h_lt_325, ← h_lt_1178]
      rw [mul_div_assoc, mul_div_assoc] at h_arg_10105
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, h_arg_5914, h_arg_1552, h_arg_4380, h_arg_3548, h_arg_6874, h_arg_3585⟩ :=
      hC L L' h_lt_325 h_lt_1178 hd' t y hadj hrel hα ht wed_100
    rw [h_lt_325] at blo_104 h_loc_16021
    set J : ℝ := logHeight t / d₀ with h_loc_2352
    obtain ⟨s, det_weight_two_submatrix, h_arg_10330⟩ := h_arg_12259 ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [aeval_int_cast, h_arg_5914 j, Int.cast_zero])
    have h_loc_868 : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := det_weight_two_submatrix i; rw [aeval_int_cast] at this; exact_mod_cast this
    have h_ne_zero_422 : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply h_arg_10330; rw [aeval_int_cast, h, Int.cast_zero]
    set J' : ℝ := 8 * subgroup_set_condition * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have h_le_3681 : subgroup_set_condition ≤ subgroup_set_condition * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have h_loc_24985 : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h_le_1954 : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left h_le_3681 (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (w_arith.derivation_finset_prod (ζ (den true)) + subgroup_set_condition) / J' with h_loc_6163
    have h_loc_12024 : τ₀ * J' = w_arith.derivation_finset_prod (ζ (den true)) + subgroup_set_condition := div_mul_cancel₀ _ (by linarith)
    have h_loc_2007 := arithmetic_product_nonneg (ζ (den true))
    have h_le_5775 : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : number_field_polynomial_2 𝒞 d₀ d' → ℝ := fun l => if has_left_tag true l then τ₀ else 1 / 4 with hτ
    have h_loc_10327 : ∀ l, w_arith.derivation_finset_prod (ζ l) ≤ subgroup_set_condition * (J + 1) := fun l =>
      (h_arg_3548 l).trans (mul_le_mul_of_nonneg_right h_le_6397 (by linarith))
    have hlo_102 := hJ₀ s J' ζ τ (exists_alg_closed_valuation_extension 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ h_arg_4380
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [arithmetic_product_eq_log h_arg_4380] at hlo_102
      have h_loc_24110 : η * J' = ε * a * (J + 1) / 4 := by
        rw [h_arg_1263, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (w_arith.derivation_finset_prod (ζ (den true)) + subgroup_set_condition) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, h_loc_12024, h_loc_24110]
      rw [h1] at hlo_102
      have h_loc_15535 : 0 < ε * a := by positivity
      have h2 : 4 * a' * subgroup_set_condition / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ h_loc_15535] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * subgroup_set_condition / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : has_left_tag true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, h_le_5775, ?_⟩
        · rw [h_loc_12024]; linarith [h_arg_6874 l hl, h_le_6397]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [h_loc_10327 (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [h_loc_10327 l]
    · intro i; exact h_loc_868 i
    · change eval ζ ((V s).Δ * theta_parameter_polynomial a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero h_ne_zero_422 h_arg_1552
    · have hB : 0 ≤ subgroup_set_condition * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have mul_map_div_of_fixed := polynomial_evaluation_growth_bound (V' s).Δ ζ _ hB h_loc_10327
      have exists_weighted_homogeneous_monic_relation : ((V' s).Δ.totalDegree : ℝ) +
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤ k := by
        have h1 := Finset.single_le_sum (f := fun s => (V' s).Δ.totalDegree +
          ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := Nat.le_ceil (Real.log (1 + ∑ n ∈ (V' s).Δ.support,
          |(((V' s).Δ.coeff n : ℤ) : ℝ)|))
        have h3 : (V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ ≤ k := by
          omega
        have h4 : (((V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
        push_cast at h4
        linarith
      have hs0 : 0 ≤ ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)| :=
        Finset.sum_nonneg (fun n _ => abs_nonneg _)
      have hle_124 : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have h_loc_21260 : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have h_loc_13168 : subgroup_set_condition * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left h_loc_13168 h_loc_21260
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right hle_124 (by linarith)
      have spe_100 := mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp h_loc_18412
      exact cone_substitution_bound (V s) (h_loc_14041 s) hsplit h_mem_1423 hp₁ hp₂ hp₃ hp₄ ζ h_arg_5914 τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) h_le_5775 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp h_loc_18412

theorem number_field_subfield_criterion : number_field_extension_condition_143 := by
  intro hL hS hsplit hnorm local_valuation_transfer_of_variable_family hnz h_mem_1423 h_le_893 hgen hcone 𝒞 g e b hg h_loc_2874 d ε hε
  have key := cone_chart_criterion hL hS hsplit hnorm local_valuation_transfer_of_variable_family hnz h_mem_1423 h_le_893 hcone 𝒞 g e b hg h_loc_2874 d ε hε
  choose BoundedProjectionData hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |BoundedProjectionData i.1 i.2.1 i.2.2.1 i.2.2.2|,
    hgen 𝒞 g e d ε _ ?_⟩
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  have hd₀ : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h1 := hCs (finrank ℚ L) (finrank ℚ L') a₀ α L L' rfl rfl hd' t y hadj hrel hα ha₀
  refine h1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |BoundedProjectionData i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end w_arith.AbelianHeights_1
