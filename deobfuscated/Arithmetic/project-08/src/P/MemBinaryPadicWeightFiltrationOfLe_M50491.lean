module
public import P.ArithmeticBoundsOfPrimeData_M49831

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem mem_binary_padic_weight_filtration_of_le {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y := by
  rw [weight_filtration_1, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem not_dvd_of_nat_abs_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem polynomial_vanishing_criterion : polynomial_zero_condition_1 := by
  intro univ hom loc γ Φ B _ _ _ s 𝓜 hs
  classical
  obtain ⟨g, ρ, hU⟩ := univ γ Φ B s 𝓜
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, 100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' :=
    ⟨_, (100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s).lt_two_pow_self⟩
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', fun l => ?_⟩
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_loc_15843 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_arg_12985, h_arg_6332, M, hM⟩ := hU I hI (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) c hc
  obtain ⟨Q, h_ne_zero_368, h_loc_7783, hQ⟩ :=
    loc p (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 hc'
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

end w_arith.V.ArithmeticReduction
