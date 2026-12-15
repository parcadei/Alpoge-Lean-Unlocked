module
public import P.NumberFieldPolynomialCondition_M04412
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction
open Fintype (card)

private theorem mem_binary_padic_weight_filtration_of_le {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y := by
  rw [weight_filtration_1, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem not_dvd_of_nat_abs_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

private theorem ultrascale_error_bounds {G : ℕ → ℕ} (hG : Num_100 G) {b x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans (hG.third_iterate_lower_bound b)

private theorem uni_113 {G : ℕ → ℕ} (hG : Num_100 G) {b g ρ s m : ℕ} (hg : g ≤ G^[3] b) (hρ : ρ ≤ G^[3] b)
    (hs : s ≤ G^[3] b) (hm : m ≤ G^[3] b) :
    100 * m * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s ≤ G^[7] b := by
  have x₁ : 100 * m ≤ G^[4] b := hG.mat_101 (ultrascale_error_bounds hG (by norm_num)) hm
  have x₂ : (ρ + 1) * g ^ s ≤ G^[5] b :=
    hG.mat_101 (hG.lev_100 hρ (ultrascale_error_bounds hG (by norm_num))) (hG.pow_le_span_bounded_monomials hg hs)
  have x₃ : 2000 * g * s ^ 3 ≤ G^[5] b :=
    hG.mat_101 (hG.mat_101 (ultrascale_error_bounds hG (by norm_num)) hg) (hG.pow_le_span_bounded_monomials hs (ultrascale_error_bounds hG (by norm_num)))
  exact hG.mat_101 (hG.mat_101 (hG.up x₁ (by norm_num)) x₂) (hG.pow_le_span_bounded_monomials x₃ (hG.up hs (by norm_num)))

private theorem pole_degree_le_of_mem {G : ℕ → ℕ} (hG : Num_100 G) {b g s c : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) : 27 * g * s ^ 2 * (4 * c) ≤ G^[10] b :=
  hG.mat_101 (hG.mat_101 (hG.mat_101 (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)) (hG.up hg (by norm_num)))
    (hG.pow_le_span_bounded_monomials (hG.up hs (by norm_num)) (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num))))
    (hG.up (hG.mat_101 (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)) hc) (by norm_num))

private theorem polynomial_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {b g s c l : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) (hl : l ≤ G^[3] b) :
    2 ^ l + 1 + (2 ^ l * s * (l + 4 * c) + 4 * c) + max (s * (l + 4 * c + 1))
      (max (27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c)) (2 * 2 ^ l)) ≤ G^[14] b := by
  have e : 2 ^ l ≤ G^[4] b := hG.two_pow_succ_le_of_scale_separation hl
  have h_loc_12923 : 4 * c ≤ G^[8] b := hG.mat_101 (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)) hc
  have n : 2 ^ l + 1 ≤ G^[5] b := hG.lev_100 e (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num))
  have lc : l + 4 * c ≤ G^[9] b := hG.lev_100 (hG.up hl (by norm_num)) h_loc_12923
  have w : 2 ^ l * s * (l + 4 * c) + 4 * c ≤ G^[11] b :=
    hG.lev_100 (hG.mat_101 (hG.up (hG.mat_101 e (hG.up hs (by norm_num))) (by norm_num)) lc) (hG.up h_loc_12923 (by norm_num))
  have k₁ : s * (l + 4 * c + 1) ≤ G^[11] b :=
    hG.mat_101 (hG.up hs (by norm_num)) (hG.lev_100 lc (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)))
  have k₂ : 27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c) ≤ G^[13] b :=
    hG.lev_100 (hG.up (pole_degree_le_of_mem hG hg hs hc) (by norm_num))
      (hG.mat_101 (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)) w)
  have k₃ : 2 * 2 ^ l ≤ G^[5] b := hG.mat_101 (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)) e
  exact hG.lev_100 (hG.up (hG.lev_100 (hG.up n (by norm_num)) w) (by norm_num))
    (max_le (hG.up k₁ (by norm_num)) (max_le k₂ (hG.up k₃ (by norm_num))))

theorem arithmetic_coeff_bound_holds : arithmetic_vanishing_of_lift_and_relation := by
  intro hom loc G G' hL univ γ Φ B _ _ _ s 𝓜 g₀ hs hB
  classical
  have hG := hL.1
  obtain ⟨g, ρ, h_loc_5280, hU⟩ := univ γ Φ B s 𝓜 g₀ hB
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s := ⟨_, rfl⟩
  have nor_101 : 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' := by
    rw [hc']; exact Nat.lt_two_pow_self
  have hsB : s + card B ≤ g₀ := by have := hB.1; omega
  have atoms : ∀ b, g₀ ≤ b → g ≤ G^[3] b ∧ s ≤ G^[3] b ∧ c' ≤ G^[7] b := by
    intro b hb
    have h_loc_1919 : G^[1] g₀ ≤ G^[3] b := hG.iterate_le_size_add_mul (by norm_num) hb
    have hg : g ≤ G^[3] b := (le_trans (Nat.le_add_right _ _) h_loc_5280).trans h_loc_1919
    have hs' : s ≤ G^[3] b := (by omega : s ≤ b).trans (hG.le_iterate_of_growth 3 b)
    refine ⟨hg, hs', ?_⟩
    rw [hc']
    exact uni_113 hG hg ((le_trans (Nat.le_add_left _ _) h_loc_5280).trans h_loc_1919) hs'
      ((by omega : card B ≤ b).trans (hG.le_iterate_of_growth 3 b))
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', ?_, fun l => ?_⟩
  · obtain ⟨hg, hs', hc⟩ := atoms g₀ le_rfl
    exact hL.le (hG.lev_100 (pole_degree_le_of_mem hG hg hs' hc)
      (hG.up (hG.mat_101 (hG.up (ultrascale_error_bounds hG (by norm_num)) (by norm_num)) hc) (by norm_num))) (by norm_num)
  obtain ⟨hg, hs', hc⟩ := atoms (g₀ + l) (Nat.le_add_right _ _)
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    hL.le (polynomial_cost_le_iterate hG hg hs' hc ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 3 _))) (by norm_num),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_loc_15843 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_arg_12985, h_arg_6332, M, hM⟩ := hU I hI (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) c hc
  obtain ⟨Q, h_ne_zero_368, h_loc_7783, hQ⟩ :=
    loc p (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 nor_101
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_ne_zero_368, mem_binary_padic_weight_filtration_of_le h_loc_7783 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_loc_13445, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, mem_binary_padic_weight_filtration_of_le h_loc_13445 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := not_dvd_of_nat_abs_lt hi (lt_of_le_of_lt (hA i) h_loc_15843)
    obtain ⟨R, h_loc_13445, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, mem_binary_padic_weight_filtration_of_le h_loc_13445 hR, hF⟩
  · obtain ⟨R, h_loc_13445, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, mem_binary_padic_weight_filtration_of_le h_loc_13445 hR, hF⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
