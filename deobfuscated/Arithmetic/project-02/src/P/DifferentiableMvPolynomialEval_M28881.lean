import P.ModelLiftingPrinciples_M51216

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open DenseRationalPlaceSystem

variable {X : Type} {n : ℕ}

private lemma polydisc_eq_pi_ball (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) :
    map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ = univ.pi fun i => ball (h_loc_4676 i) (ρ i) := by
  ext ζ
  simp [map_pow_and_aeval_of_map_mul_right, dist_eq_norm]

private lemma is_open_polydisc (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) : IsOpen (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) := by
  rw [polydisc_eq_pi_ball]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma convex_polydisc (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) : Convex ℝ (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) := by
  rw [polydisc_eq_pi_ball]
  exact convex_pi fun i _ => convex_ball _ _

private lemma polydisc_subset_ball {h_loc_4676 c : Space_1 n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : h_loc_4676 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - h_loc_4676 i) + (h_loc_4676 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - h_loc_4676 i‖ + ‖h_loc_4676 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma norm_support_product (a : Fin n → ℕ) (ζ : Space_1 n) :
    ‖exists_mul_representative a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [exists_mul_representative, norm_prod, Finset.prod_filter]

private lemma coordinate_ne_zero_of_product_ne_zero {a : Fin n → ℕ} {ζ : Space_1 n} (h : exists_mul_representative a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma differentiable_mv_polynomial_eval (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space_1 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space_1 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma is_open_substitution_locus (T : PowerSeriesFrobeniusLift X n) : IsOpen T.prime_quotient_substitution_relations :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma monomial_blowup_compatibility_1 [TopologicalSpace X] (analytic_continuity_eq_2 : matrix_orbit_order_growth) (differential_continuity_law : analytic_function_derivative_condition)
    {U : BoundaryClosedFlags X n} {A : Tow_100 X} {T : PowerSeriesFrobeniusLift X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.radial_contraction_and_connected) (hT : T.FiniteLeftContinuousFiltration U)
    (hθ : T.isomorphic_blowup_sequences θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (dif_105 : A.bounded_polynomial_representation_1 U θ) {h_loc_4676 : Space_1 n} {ρ : Fin n → ℝ}
    (hsub : map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.IterateUpperBound j) (hz : A.proj j z = T.ι h_loc_4676) :
    ∃ τ, (T.V.pull (A.proj j)).evaluation_chart_condition (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations) τ ∧ τ h_loc_4676 = z ∧
      ∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations, A.proj j (τ ζ) = T.ι ζ := by
  have h_exists_69 := hT.2.2
  have hmono : ∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      has_equivariant_lift A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have h_loc_17868 : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (h_loc_17868.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : frobenius_lift_compatibility T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨h_exists_154, h_loc_11950⟩ := analytic_continuity_eq_2 n X U T θ a _ hU hT hθ hdisc
    have house_zero_2 : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := dif_105 _ _ h_exists_154 h_loc_11950
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [house_zero_2]; simp)
  obtain ⟨-, hlift⟩ := differential_continuity_law n X A.Z A.G A.π T.ι (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (is_open_polydisc h_loc_4676 ρ) (convex_polydisc h_loc_4676 ρ) (differentiable_mv_polynomial_eval T.V.Δ).differentiableOn
    (h_exists_69.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, h_loc_6168, h_loc_6163, h_arg_4884⟩ := hlift h_loc_4676 w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.IterateUpperBound j), ⟨is_open_polydisc h_loc_4676 ρ |>.inter (is_open_substitution_locus T), ?_, ?_⟩,
    by simp [h_loc_6163], fun ζ _ => h_arg_4884 ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (h_loc_6168.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := h_arg_4884 ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (h_exists_69.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (h_exists_69.2.2 ζ hζ.2).2⟩

private lemma monomial_blowup_compatibility [TopologicalSpace X] (analytic_continuity_eq_2 : matrix_orbit_order_growth) (differential_continuity_law : analytic_function_derivative_condition)
    {U : BoundaryClosedFlags X n} {A : Tow_100 X} {T : PowerSeriesFrobeniusLift X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.radial_contraction_and_connected)
    (hT : T.FiniteLeftContinuousFiltration U) (hθ : T.isomorphic_blowup_sequences θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (dif_105 : A.bounded_polynomial_representation_1 U θ) {j : ℕ}
    {f : A.IterateUpperBound j → ℂ} {M C h_arg_6919 : ℝ}
    (hcan : ∀ ζ ∈ T.prime_quotient_substitution_relations, T.J (T.ι ζ) / exists_mul_representative a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / exists_mul_representative a ζ‖ ^ 2)| ≤ h_arg_6919) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) (τ : Space_1 n → A.IterateUpperBound j), (∀ i, 0 < ρ i) → h_loc_4676 ∈ T.prime_quotient_substitution_relations →
      map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).evaluation_chart_condition (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations) τ →
      (∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ h_loc_4676)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_loc_4676)) * ‖T.J (T.ι h_loc_4676)‖ ^ 2)
    {z : A.IterateUpperBound j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp h_arg_6919 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have h_loc_16687 := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with h_arg_1444
  set h_loc_4676 := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have h_loc_15205 : T.r ≤ R := by linarith
  set s := T.r / R with h_arg_579
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 h_loc_15205
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : h_loc_4676 ∈ T.prime_quotient_substitution_relations := ⟨ball_subset_ball (by linarith) hball, h_loc_16687.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan h_loc_4676 hdom
  have h_loc_3489 : exists_mul_representative a h_loc_4676 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖h_loc_4676 i‖ ≤ R := by
    intro i
    have h1 : ‖h_loc_4676 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖h_loc_4676 i‖ = ‖(h_loc_4676 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖h_loc_4676 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖h_loc_4676 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have h_lt_112 : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (coordinate_ne_zero_of_product_ne_zero h_loc_3489 h)
    · exact one_pos
  have h_le_1071 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖h_loc_4676 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [h_arg_579]; field_simp
    · linarith
  have h_le_414 : ∀ i, 0 < a i → ρ i ≤ ‖h_loc_4676 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ⊆ ball T.c (2 * T.r) := polydisc_subset_ball hr hball h_le_1071
  have hO : ∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [h_le_414 i hi]
  obtain ⟨τ, hτ, h_loc_6163, h_arg_4884⟩ := monomial_blowup_compatibility_1 analytic_continuity_eq_2 differential_continuity_law hU hT hθ dif_105 hsub hO j z hι.symm
  have hB := hbound h_loc_4676 ρ τ h_lt_112 hdom hsub hτ h_arg_4884
  rw [h_loc_6163, hι] at hB
  rw [hι] at hκ hl
  have height_bound_prod : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
    rw [norm_support_product, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have h_lt_806 : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + h_arg_6919) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / exists_mul_representative a h_loc_4676‖ ^ 2 := by positivity
    have exh_100 : Real.log (‖T.J x / exists_mul_representative a h_loc_4676‖ ^ 2) ≤ κ x + h_arg_6919 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 exh_100
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by positivity
  have hlo_102 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp h_arg_6919 * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 ≤
        C * M * Real.exp h_arg_6919 * Real.exp (κ x + φ x) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [height_bound_prod]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + h_arg_6919) * ‖exists_mul_representative a h_loc_4676‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_lt_806 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp h_arg_6919 * Real.exp (κ x + φ x) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_lt_54 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_arg_579, ← inv_pow, inv_div]
  rw [h_lt_54, mul_assoc (C * M * Real.exp h_arg_6919), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hlo_102

theorem analytic_compatibility_criterion : core_compatibility_condition := by
  intro exists_bihomogeneous_coordinates common bound discriminant_and_growth_bounds differential_continuity_law analytic_continuity_eq_2 n N X _ U A T θ κ Λ a hU hcov h_loc_20864 h_cont_85 hT dif_105 j f hf
  obtain ⟨hfhol, hfzero, h_arg_14499⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.Isc_100 π (A.N j).index := (discriminant_and_growth_bounds X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).paired_integrals_eq_diagonal fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with h_arg_5284
  have hM : ((U.pull π).paired_integrals_eq_diagonal fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [h_arg_5284]
    exact (ENNReal.coe_toNNReal h_arg_14499.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) h_cont_85 (hT γ).2.1
  choose h_arg_838 h_arg_1599 h_arg_496 using hSB
  choose h_arg_6919 h_arg_4894 using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => h_arg_838 γ * M * Real.exp (h_arg_6919 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_loc_10744
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := h_arg_1599 γ
    positivity
  have hlo_102 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz szp_100
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz szp_100
    have h := monomial_blowup_compatibility analytic_continuity_eq_2 differential_continuity_law hU (hcov.1 γ) (hT γ).1 dif_105 (h_arg_4894 γ)
      (mul_nonneg (h_arg_1599 γ) M.2)
      (fun h_loc_4676 ρ τ h1 h2 h3 h4 h5 => h_arg_496 γ _ π _ f M h_loc_4676 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (szp_100 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have h_loc_16687 := (exists_bihomogeneous_coordinates.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n _ (U.pull π) h_loc_16687).2.2.2.2.2.1 f hfhol
  have h_loc_17325 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have mem_bot_of_is_algebraic : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_loc_20864.comp h_loc_17325 fun _ hz => hz).add (h_cont_85.comp h_loc_17325 fun _ hz => hz)).rexp
  have h_loc_17519 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_loc_17519 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((mem_bot_of_is_algebraic z hz).mono hsub)
    fun z' hz' => hlo_102 z' hz'.1 hz'.2

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
