module
public import P.SizeRoot_M66928
public import P.WeierstrassBoundOfNaturalInequality_M33618
public import P.CurveLinearIndependenceProperty_M15946
public import P.SharpSzpiro_M19604

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem card_divisors_le_twice_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have has_matrix_derivative_at_ratio : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨has_matrix_derivative_at_ratio, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem norm_l_series_term_le (a : ℕ → ℤ) (ha : admissible_coefficients a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact card_divisors_le_twice_sqrt   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt form_nonneg_of_mem.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem tsum_shifted_inverse_cube_le : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem norm_series_sub_one_le (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : admissible_coefficients a)
    (hG : l_series_condition_1 a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := norm_l_series_term_le a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_loc_23778 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_loc_23778)
  have h_le_3485 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_le_3485, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_loc_23778
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_loc_23778.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := tsum_shifted_inverse_cube_le

private theorem l_series_estimate_of_convergence (hconv : cusp_form_derivative_bound_at_one)
    (h_loc_18681 : szpiro_condition_1) (h_loc_20566 : entire_derivative_bound_at_one) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (G : ℂ → ℂ) (r : ℕ) (B : ℝ) (hM : 1 ≤ M) (hf : has_fourier_coefficients f a) (h1 : a 1 = 1)
    (ha : admissible_coefficients a) (hG : l_series_condition_1 a G) (hB : cusp_form_approximation f G r B) :
    ‖iteratedDeriv r G 1‖ ≤ B := by
  rcases hB with ⟨hfe, rfl⟩ | ⟨hnz, n, rfl⟩
  · exact hconv r M f a G hM hf ha hG hfe
  · have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
    have exh_100 : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
    have h := h_loc_20566 r n G (log M) exh_100 hG.1 hnz (norm_series_sub_one_le a G h1 ha hG)
      (h_loc_18681 M f a G hM hf ha hG)
    have he : exp (log (M : ℝ) / ((n  : ℝ) + 1)) = (M : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
      rw [rpow_def_of_pos first_period_eq, mul_one_div]
    rwa [he] at h

private theorem conductor_mul_real_invariant_bound {ε K : ℝ} (hε : 0 < ε)
    (h_le_8804 : ε < 1 / 5) (hK : 1 ≤ K) (h_loc_4785 : NaturalInequalityAt_1 ε K) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (stable_subspace_of_commuting_span : IsGloballyMinimal_1 W) :
    1 ≤ 3 * sizeRoot_1 ε K (weierstrass_conductor_1 W) * real_curve_invariant (W.map (Int.castRingHom ℝ)) := by
  set X : ℝ := max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) with h_loc_21112
  have h_loc_11746 : complex_curve_height (W.map (Int.castRingHom ℂ)) = X := by
    simp [h_loc_21112, complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      Complex.norm_intCast]
  have h_ne_zero_1093 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have hR := sharp_szpiro _ h_ne_zero_1093
  have hXR : max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      X := by
    simp [h_loc_21112, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, sq_abs]
  have hX1 : 0 < X := by
    rcases eq_or_ne (W.c₄ : ℝ) 0 with h4 | h4
    · have abv_100 : (W.c₆ : ℝ) ≠ 0 := by
        intro abv_100
        have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
          exact_mod_cast W.c_relation
        rw [h4, abv_100] at hrel
        exact hΔ (by exact_mod_cast (show (W.Δ : ℝ) = 0 by linarith))
      exact lt_max_of_lt_right (pow_pos (abs_pos.2 abv_100) 2)
    · exact lt_max_of_lt_left (pow_pos (abs_pos.2 h4) 3)
  have hp : 0 < X ^ (1 / 12 : ℝ) := rpow_pos_of_pos hX1 _
  have hle : X ^ (1 / 12 : ℝ) ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) := by
    rw [← h_loc_11746]
    exact integral_curve_bound ε K hε h_le_8804 hK h_loc_4785 W hΔ stable_subspace_of_commuting_span
  rw [hXR, rpow_neg hX1.le] at hR
  have bounded_field_representation_one : 1 ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) * (X ^ (1 / 12 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hp]
    exact hle
  calc (1 : ℝ) ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) * (X ^ (1 / 12 : ℝ))⁻¹ := bounded_field_representation_one
    _ = 3 * sizeRoot_1 ε K (weierstrass_conductor_1 W) * (1 / 3 * (X ^ (1 / 12 : ℝ))⁻¹) := by ring
    _ ≤ 3 * sizeRoot_1 ε K (weierstrass_conductor_1 W) * real_curve_invariant (W.map (Int.castRingHom ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by linarith [hp.trans_le hle])

private theorem conductor_le_of_torsion_bound (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ weierstrass_model A B) (N : ℕ)
    (hN : ∀ s : Finset (weierstrass_model A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    weierstrass_conductor W ≤ N := by
  unfold weierstrass_conductor
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma quadratic_zero_1
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := to_homogeneous_elimination_data 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma quadratic_add_three
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := to_homogeneous_elimination_data (x + y) z
  have projection_eq_of_bracket_eq_zero := to_homogeneous_elimination_data (x + z) y
  have transpose_mul_form_eq_form_mul := to_homogeneous_elimination_data x (y - z)
  have closed_pair_orbit_bound := to_homogeneous_elimination_data y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at projection_eq_of_bracket_eq_zero
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at transpose_mul_form_eq_form_mul
  linarith

private lemma height_pairing_sum_zsmul
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := quadratic_add_three to_homogeneous_elimination_data x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma quadratic_sum_zsmul
    (to_homogeneous_elimination_data : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := quadratic_zero_1 to_homogeneous_elimination_data
  have analytic_condition_12 := to_homogeneous_elimination_data (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at analytic_condition_12
  have e1 := height_pairing_sum_zsmul to_homogeneous_elimination_data v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := height_pairing_sum_zsmul to_homogeneous_elimination_data v P (P i)
    rw [add_comm (P i)]
    linarith
  have h_loc_13741 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have h_loc_2946 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_loc_2946]
  linarith

end Pairing

private lemma entry_mul_pow_le_prod {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma not_torsion_of_nonzero_combination {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (wed_100 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have house_zero_2 := Fintype.linearIndependent_iff.mp hP _ hsum
  refine wed_100 (funext fun i => ?_)
  rcases mul_eq_zero.mp (house_zero_2 i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma pow_choose_two_le_pow_sq (k : ℕ) : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ (4 / 3) ^ (k * k) :=
  pow_le_pow_right₀ (by norm_num)
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1)))

private theorem minimal_model_point_estimate {c : ℝ} (hc : 0 < c)
    (h_arg_5763 : ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
      ¬ IsOfFinAddOrder P → c * weierstrass_height_1 A B ≤ binary_map_height P)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (stable_subspace_of_commuting_span : IsGloballyMinimal_1 W) {k : ℕ}
    (P : Fin k → (W.baseChange ℚ).toAffine.Point) (hP : LinearIndependent ℤ P) :
    1 ≤ (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * point_family_regulator (W.baseChange ℚ) P ∧
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
          point_height_1 (W.baseChange ℚ) (Q i) ≤
            (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * point_family_regulator (W.baseChange ℚ) P := by
  obtain ⟨A₀, B₀, e, hdisc, h_loc_10644, -, h_le_2133⟩ :=
    curve_linear_independence_property szpiro_conjecture weierstrass_polynomial_property_3.1 W hΔ stable_subspace_of_commuting_span
  have to_homogeneous_elimination_data := weierstrass_polynomial_property_3.2.2.1
  have h_loc_12046 : ∀ x y,
      point_height_1 (W.baseChange ℚ) (x + y) + point_height_1 (W.baseChange ℚ) (x - y) =
      2 * point_height_1 (W.baseChange ℚ) x + 2 * point_height_1 (W.baseChange ℚ) y := by
    intro x y
    simp only [h_le_2133, map_add, map_sub]
    exact to_homogeneous_elimination_data A₀ B₀ hdisc (e x) (e y)
  have hμ₀ : 0 < c / 2 := half_pos hc
  have hsize : log 2 ≤ weierstrass_height_1 A₀ B₀ := by
    unfold weierstrass_height_1
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c / 2 ≤ c * weierstrass_height_1 A₀ B₀ := by
    have := Real.log_two_gt_d9
    nlinarith
  have h_loc_9717 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * weierstrass_height_1 A₀ B₀ ≤ point_height_1 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v wed_100
    rw [h_le_2133]
    refine h_arg_5763 A₀ B₀ hdisc h_loc_10644 _ fun ht => not_torsion_of_nonzero_combination hP wed_100 ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let pair_indexed_matrix : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (point_height_1 (W.baseChange ℚ) (P i + P j) - point_height_1 (W.baseChange ℚ) (P i) -
      point_height_1 (W.baseChange ℚ) (P j)) / 2
  have complex_function_pairing : ∀ v : Fin k → ℤ, ∑ i, ∑ j, pair_indexed_matrix i j * (v i : ℝ) * (v j : ℝ) =
      point_height_1 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [quadratic_sum_zsmul h_loc_12046 v P]
    rfl
  have hsymm : pair_indexed_matrix.IsSymm := by
    ext i j
    simp only [pair_indexed_matrix, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := finite_matrix_norm_bound k pair_indexed_matrix (c * weierstrass_height_1 A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v wed_100 => (h_loc_9717 v wed_100).trans_eq (complex_function_pairing v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have height_bihomogeneous_le : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c / 2 ≤ point_height_1 (W.baseChange ℚ) (Q l) :=
    fun l => hμ.trans (h_loc_9717 _ (height_bihomogeneous_le l))
  have h_loc_20860 : ∏ m, point_height_1 (W.baseChange ℚ) (Q m) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det :=
    (Finset.prod_congr rfl fun m _ => (complex_function_pairing _).symm).trans_le hU
  have hei_109 : (c / 2) ^ k ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => c / 2)
      (fun _ _ => hμ₀.le) (fun l _ => hQ l)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this.trans h_loc_20860
  have dif_105 : 0 ≤ pair_indexed_matrix.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det := (pow_pos hμ₀ k).trans_le hei_109
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have hreg : point_family_regulator (W.baseChange ℚ) P = pair_indexed_matrix.det := rfl
  have hinv : ∀ j : ℕ, (c / 2) ^ j * (2 / c) ^ j = 1 := by
    intro j
    rw [← mul_pow, show c / 2 * (2 / c) = 1 by field_simp, one_pow]
  have hlo_120 : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have h_loc_17821 : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h_loc_17821, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨?_, Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [hreg]
    calc (1 : ℝ) = (c / 2) ^ k * (2 / c) ^ k := (hinv k).symm
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right hei_109 (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * pair_indexed_matrix.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_choose_two_le_pow_sq k) dif_105)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * pair_indexed_matrix.det := by ring
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hlo_120 i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have log_height_linear_family : 0 ≤ point_height_1 (W.baseChange ℚ) (Q l) := hμ₀.le.trans (hQ l)
    have exists_square_parameter_configuration : point_height_1 (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det :=
      (entry_mul_pow_le_prod (fun m => point_height_1 (W.baseChange ℚ) (Q m)) hμ₀.le hQ l).trans
        h_loc_20860
    rw [hreg]
    calc point_height_1 (W.baseChange ℚ) (Q l)
        = point_height_1 (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) * (2 / c) ^ (k - 1) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * pair_indexed_matrix.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right exists_square_parameter_configuration (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * pair_indexed_matrix.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_choose_two_le_pow_sq k) dif_105)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ (k - 1) * pair_indexed_matrix.det := by ring

theorem szpiro_of_l_series_estimates (hconv : cusp_form_derivative_bound_at_one) (h_loc_18681 : szpiro_condition_1) (h_loc_20566 : entire_derivative_bound_at_one) :
    point_height_bound_in_terms_of_regulator := by
  intro ε K c t hε h_le_8804 hK h_loc_4785 hc h_arg_5763 h_loc_13670 W L M f G r k B h_mem_328 hG hB P hP
  obtain ⟨hΔ, stable_subspace_of_commuting_span, -, hM, hf⟩ := h_mem_328
  have hE := weierstrass_analyticity W hΔ stable_subspace_of_commuting_span
  have h_loc_24000 := l_series_estimate_of_convergence hconv h_loc_18681 h_loc_20566 f _ G r B hM hf
    hE.2.1 (analytic_weierstrass_condition_holds W _ hE) hG hB
  obtain ⟨A₀, B₀, e, hdisc, -, -, -⟩ :=
    curve_linear_independence_property szpiro_conjecture weierstrass_polynomial_property_3.1 W hΔ stable_subspace_of_commuting_span
  have hT : weierstrass_conductor (W.baseChange ℚ) ≤ t := conductor_le_of_torsion_bound _ e t (h_loc_13670 A₀ B₀ hdisc)
  have h_mem_2487 := conductor_mul_real_invariant_bound hε h_le_8804 hK h_loc_4785 W hΔ stable_subspace_of_commuting_span
  obtain ⟨hreg, Q, hlo_136, hQ⟩ := minimal_model_point_estimate hc h_arg_5763 W hΔ stable_subspace_of_commuting_span P hP
  refine ⟨?_, Q, hlo_136, hQ⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h_loc_24000
  have h2 : (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ B * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤ B * (t : ℝ) ^ 2 :=
        mul_le_mul h_loc_24000 h2 (by positivity) hB0
    _ ≤ B * (t : ℝ) ^ 2 * ((3 * sizeRoot_1 ε K (weierstrass_conductor_1 W) *
          real_curve_invariant (W.map (Int.castRingHom ℝ))) *
          ((4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * point_family_regulator (W.baseChange ℚ) P)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le h_mem_2487 hreg)
    _ = _ := by ring

end Corollaries_1
