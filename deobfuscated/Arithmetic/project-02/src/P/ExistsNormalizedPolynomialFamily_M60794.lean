import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} {n d : ℕ}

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

private lemma injective_of_discriminant_ne_zero {y : Space_1 d} (h : field_tower_derivation_property_of_uniformity y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra eva_108
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm eva_108, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma norm_support_product (a : Fin n → ℕ) (ζ : Space_1 n) :
    ‖exists_mul_representative a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [exists_mul_representative, norm_prod, Finset.prod_filter]

private lemma coordinate_ne_zero_of_product_ne_zero {a : Fin n → ℕ} {ζ : Space_1 n} (h : exists_mul_representative a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma prod_pow_ne_zero_2 {a : Fin n → ℕ} {ζ : Space_1 n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def exists_normalized_polynomial_family (Y : Space_1 (d + 2)) : Space_1 (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma fin_one_ne_zero : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma injective_normalized_family {Y : Space_1 (d + 2)} (h : Function.Injective Y) :
    Function.Injective (exists_normalized_polynomial_family Y) := by
  have hei_103 : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne fin_one_ne_zero)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' hei_103, sub_left_inj] at hij'

private lemma normalized_family_eq_of_scaled {y Y : Space_1 (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : exists_normalized_polynomial_family Y = y := by
  have period_pairing_sequence : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← period_pairing_sequence, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have h_mem_1528 : Y 0 = 0 := (mul_eq_zero.1 (by rw [← period_pairing_sequence, h0])).resolve_left hl
  have h_le_6454 : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [exists_normalized_polynomial_family, h_mem_1528, sub_zero]
  rw [period_pairing_sequence j, div_eq_iff h_le_6454]
  linear_combination (-Y j) * e1

private lemma continuous_on_normalized_family {O : Set (Space_1 n)} {Y : Space_1 n → Space_1 (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => exists_normalized_polynomial_family (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne fin_one_ne_zero)

private lemma monomial_blowup_compatibility [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : smooth_family_condition)
    {U : BoundaryClosedFlags X n} {T : PowerSeriesFrobeniusLift X n} {y : X → Space_1 (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C h_arg_6919 : ℝ} (hT : T.FiniteLeftContinuousFiltration U) (hcover : T.V.Isc_100 π e) (hlift : pullback_coordinate_condition y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.WeightedCoordinateMonomial y a)
    (hcan : ∀ ζ ∈ T.prime_quotient_substitution_relations, T.J (T.ι ζ) / exists_mul_representative a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / exists_mul_representative a ζ‖ ^ 2)| ≤ h_arg_6919) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) (τ : Space_1 n → X'), (∀ i, 0 < ρ i) → h_loc_4676 ∈ T.prime_quotient_substitution_relations →
      map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).evaluation_chart_condition (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations) τ →
      (∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations, π (τ ζ) = T.ι ζ) →
        ‖f (τ h_loc_4676)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_loc_4676)) * ‖T.J (T.ι h_loc_4676)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp h_arg_6919 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have h_loc_16687 := hT.1.1
  obtain ⟨-, hr, h_exists_69⟩ := hT
  set h_loc_4676 := T.V.p (π z)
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
  obtain ⟨l, Y, h_arg_7740, h_exists_169, h_loc_2679, h_le_854⟩ := hmono
  have hinj : ∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine injective_of_discriminant_ne_zero fun hg => ?_
    have h1 := (h_le_854 ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact prod_pow_ne_zero_2 (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have h_ne_zero_408 : T.V.evaluation_chart_condition {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(is_open_polydisc h_loc_4676 ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      h_exists_69.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => h_exists_69.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have h_loc_4613 : {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : h_loc_4676 ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ := fun i => by simpa using h_lt_112 i
  obtain ⟨τ, hτ, h_loc_6163, h_arg_4884⟩ := lift n (d + 2) e X X' T.V y π (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) T.ι (fun ζ => exists_normalized_polynomial_family (Y ζ)) h_loc_4676 z hcover
    hlift (is_open_polydisc h_loc_4676 ρ) (convex_polydisc h_loc_4676 ρ) h_ne_zero_408 (continuous_on_normalized_family (h_exists_169.mono hsub) hinj)
    (fun ζ hζ => ⟨injective_normalized_family (hinj ζ hζ),
      fun hΔ => normalized_family_eq_of_scaled (h_loc_2679 ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [h_loc_4613] at hτ
  have hB := hbound h_loc_4676 ρ τ h_lt_112 hdom hsub hτ fun ζ hζ => h_arg_4884 ζ hζ.1 hζ.2.2
  rw [h_loc_6163, hι] at hB
  rw [hι] at hκ hl
  have height_bound_prod : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
    rw [norm_support_product, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have h_lt_806 : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + h_arg_6919) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / exists_mul_representative a h_loc_4676‖ ^ 2 := by positivity
    have exh_100 : Real.log (‖T.J (π z) / exists_mul_representative a h_loc_4676‖ ^ 2) ≤ κ (π z) + h_arg_6919 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 exh_100
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by positivity
  have hlo_102 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp h_arg_6919 * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 ≤
        C * M * Real.exp h_arg_6919 * Real.exp (κ (π z) + φ (π z)) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [height_bound_prod]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + h_arg_6919) * ‖exists_mul_representative a h_loc_4676‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_lt_806 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp h_arg_6919 * Real.exp (κ (π z) + φ (π z)) * ‖exists_mul_representative a h_loc_4676‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_lt_54 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_arg_579, ← inv_pow, inv_div]
  rw [h_lt_54, mul_assoc (C * M * Real.exp h_arg_6919), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hlo_102

theorem integral_matrix_condition_28 : boundary_flag_growth_of_matrix_lifting := by
  intro exists_bihomogeneous_coordinates common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, h_arg_14499⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have h_loc_22623 := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.exists_simultaneous_valuation_witness y κ v) U.Ω := (h_loc_22623 v).2.1
  have h_loc_20864 : ContinuousOn κ U.Ω := by
    have h := (h_loc_22623 (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [BoundaryClosedFlags.exists_simultaneous_valuation_witness]
  set M : ℝ≥0 := ((U.pull π).paired_integrals_eq_diagonal fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.exists_simultaneous_valuation_witness y κ v (π z)))).toNNReal
    with h_arg_5284
  have hM : ((U.pull π).paired_integrals_eq_diagonal fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.exists_simultaneous_valuation_witness y κ v (π z)))) ≤ M := by
    rw [h_arg_5284]
    exact (ENNReal.coe_toNNReal h_arg_14499.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.exists_simultaneous_valuation_witness y κ v) hU (hA.covers.1 γ) hφc ((h_loc_22623 v).2.2 γ)
  choose h_arg_838 h_arg_1599 h_arg_496 using hSB
  choose h_arg_6919 h_arg_4894 using hA.canonical
  set K : Fin N → ℝ := fun γ => h_arg_838 γ * M * Real.exp (h_arg_6919 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_loc_10744
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := h_arg_1599 γ
    positivity
  have hlo_102 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.exists_simultaneous_valuation_witness y κ v (π z)) := by
    intro z hz szp_100
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz szp_100
    have hcover : (T γ).V.Isc_100 π e :=
      ((exists_bihomogeneous_coordinates.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := monomial_blowup_compatibility lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (h_arg_4894 γ) (mul_nonneg (h_arg_1599 γ) M.2)
      (fun h_loc_4676 ρ τ h1 h2 h3 h4 h5 => h_arg_496 γ X' π e f M h_loc_4676 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (szp_100 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have h_loc_16687 := (exists_bihomogeneous_coordinates.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X' (U.pull π) h_loc_16687).2.2.2.2.2.1 f hfhol
  have h_loc_17325 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have mem_bot_of_is_algebraic : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.exists_simultaneous_valuation_witness y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_loc_20864.comp h_loc_17325 fun _ hz => hz).add (hφc.comp h_loc_17325 fun _ hz => hz)).rexp
  have h_loc_17519 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_loc_17519 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((mem_bot_of_is_algebraic z hz).mono hsub)
    fun z' hz' => hlo_102 z' hz'.1 hz'.2

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
