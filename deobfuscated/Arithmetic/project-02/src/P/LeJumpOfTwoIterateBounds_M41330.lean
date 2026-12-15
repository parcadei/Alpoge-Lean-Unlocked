import P.PairHeightBound_M35364
import P.UniformBoundAndConductorEq_M44469

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module NumberField Polynomial

theorem field_estimate_of_line_and_cover_bounds {G G' : ℕ → ℕ} (fin : sharp_mordell_bound) (differential_membership_iff : genus_zero_and_separable_polynomial_realization) (le : ∀ s, G' s ≤ G s)
    (lines : ∀ s : ℕ, ∀ n ≤ s, sharp_mordell_rank_bound n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (G s))
    (valuation_cover_family : ∀ s g n : ℕ, 0 < g → g + n ≤ s → uniform_height_estimate g n s (1 / (s + 1)) (G' s)) : sharp_mordell_bound_condition G := by
  intro s F _ _ P deg sum
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have key (B : ℕ) (hB : B ≤ G s) : bound (fin F P).toFinset (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B ≤
      finrank ℚ F * ((1 + 1 / (s + 1)) * P.conductor_1 + G s) := by
    rw [(uniform_bound_and_conductor_eq (fin F P) _ _).2, mul_add (finrank ℚ F : ℝ)]
    exact add_le_add le_rfl ((Nat.cast_le.2 hB).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one))
  have good := (uniform_bound_and_conductor_eq (fin F P) 0 0).1
  refine ⟨fun E _ _ _ u f n α hu hf => ?_, fun j I pos hj hI => ?_⟩
  · have card : n = P.residue_degree_eq_finrank_of_surjective := by
      rw [← (((differential_membership_iff F).1 P).2 u f hu).2, ← natDegree_map (algebraMap F E), hf, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1
      ((lines s n (by omega) F E P u f α _ deg hu hf good).trans (key _ le_rfl))
    rwa [← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E), finrank_mul_finrank] at this
  · obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ := valuation_cover_family s _ _ pos sum F P j I _ deg rfl rfl hj hI good
    exact ⟨E, _, ‹_›, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (key _ (le s)) (Nat.cast_nonneg _))⟩

theorem field_bound_of_sharp_mordell {G : ℕ → ℕ} (weierstrass_prime_specialization : pair_height_sharp_mordell_conjecture) (scaled_ball_mean_le_integral : sharp_mordell_bound_condition G) : iterate_bound_condition G := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, relative_function_field_iff_valuation_patch_cover, -, hk, mem_valuation_subring_of_monic, all⟩
  obtain ⟨c', hc⟩ := weierstrass_prime_specialization γ (n - 1) (by omega) Φ ν ν' s r k relative_function_field_iff_valuation_patch_cover hk mem_valuation_subring_of_monic
  refine ⟨c + c', fun d F _ _ deg le P gen card => ?_⟩
  obtain ⟨w, hw, mab_100⟩ := all F P gen card
  linarith [(abs_le.1 mab_100).2, hc F P w gen hw _ (scaled_ball_mean_le_integral d F P deg (by omega))]

theorem le_jump_of_two_iterate_bounds {G : ℕ → ℕ} (h : ∀ b, b < G b) (b : ℕ) : G b ≤ V.EffectiveForm_1.jump_1 G b := by
  have le (n b : ℕ) : b ≤ G^[n] b := Function.id_le_iterate_of_id_le (fun b => (h b).le) n b
  have pos : 0 < G^[99] b := ((Nat.zero_le b).trans_lt (h b)).trans_le (le 98 (G b))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 pos
  rw [V.EffectiveForm_1.jump_1, hn]
  exact le n (G b)

theorem mordell_bound_le_succ (n b : ℕ) : mordell_bound_1 n b ≤ mordell_bound_1 (n + 1) b := by
  have succ (n : ℕ) : mordell_bound_1 (n + 1) = V.EffectiveForm_1.jump_1 (mordell_bound_1 n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : ∀ b, b < mordell_bound_1 n b := by
    induction n with
    | zero => exact fun b => (Nat.le_add_right b 5).trans_lt (lt_ack_right _ _)
    | succ n ih => exact fun b => succ n ▸ (ih b).trans_le (le_jump_of_two_iterate_bounds ih b)
  exact succ n ▸ le_jump_of_two_iterate_bounds (lt n) b

end w_arith.SmoothCurve_1
