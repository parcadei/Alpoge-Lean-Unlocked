import P.SkolemPositivityCriterion_M16422
import P.ExistsAnglePow_M43685

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

def polynomial_parameter_bounds_1 (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a' u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      dominantCount_1 β Q = 6 → ¬IsCriticalClass_1 7 β Q → ¬IsStableClass_1 β Q → ¬IsOscillatingClass_1 β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), dominantPart_1 β Q x m = dominantModulus_1 β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def uniform_polynomial_estimate_1 : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ polynomial_parameter_bounds_1 a b c g κ

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_complex_finset {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => combinatorial_cutoff (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (primrec_pow.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have algebraic_relation_of_cofinite_specializations := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold combinatorial_cutoff
  exact mul (algebraic_relation_of_cofinite_specializations 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (algebraic_relation_of_cofinite_specializations 72) hb)
    (mul (algebraic_relation_of_cofinite_specializations 32) hc)))) (mul (algebraic_relation_of_cofinite_specializations 16) (pow hκ hM))) (mul (mul (algebraic_relation_of_cofinite_specializations 18) ha) hc)) (algebraic_relation_of_cofinite_specializations 24)))

theorem dominant_modulus_pos_of_six_dominant {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : dominantCount_1 β Q = 6) : 0 < s ∧ 0 < dominantModulus_1 β := by
  obtain ⟨i, hi⟩ : (dominantIndices_1 β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [dominantCount_1, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = dominantModulus_1 β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem computable_of_finite_type (h_loc_24298 : SignThresholdEffective_1) (h_loc_11430 : skolem_positivity_condition_1)
    (polynomial_support_condition_holds_4 : uniform_polynomial_estimate_1) : skolem_dominance_condition := by
  obtain ⟨finite_encoding_bound, h_le_7064, hS⟩ := h_loc_24298
  obtain ⟨operators_commute, W, h_loc_4797, hW, hL⟩ := h_loc_11430
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := polynomial_support_condition_holds_4
  refine ⟨fun p => max (max p.1 (operators_commute p.2.1 p.2.2) + W p.2.1 p.2.2)
    (combinatorial_cutoff (max p.1 (finite_encoding_bound p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have homogeneous_relation_matrix := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact homogeneous_relation_matrix (Primrec.nat_add.to_comp.comp (homogeneous_relation_matrix hN (two h_loc_4797)) (two hW))
      (computable_complex_finset (homogeneous_relation_matrix hN (two h_le_7064)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD automorphy_function_size hstab
    by_cases h_arg_14084 : IsOscillatingClass_1 β Q
    · obtain ⟨m, hm1, par_101, hneg⟩ := hL k H a' u hu r hr s β Q hf h_arg_14084
        (max N (operators_commute k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans par_101.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := dominant_modulus_pos_of_six_dominant hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, h_loc_23078, h_loc_7283, hC, level_ne_one, h_loc_12021, h_mem_2233, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD automorphy_function_size hstab h_arg_14084
    have h_loc_14133 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, par_101, hneg⟩ := unit_circle_separation_bound (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [h_loc_14133]; exact hA) h_loc_23078 h_loc_7283 hC (by omega)
      (by rw [h_loc_14133]; exact level_ne_one) (by rw [h_loc_14133]; exact h_loc_12021)
      (h_mem_2233.imp (fun h => ⟨Nat.succ_pos _, by rw [h_loc_14133]; exact h⟩) id) (max N (finite_encoding_bound k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans par_101 (le_max_right _ _), ?_⟩
    have h_lt_693 : dominantPart_1 β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (skolemPeriod_1 k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) h_lt_693.le
      linarith
    exact_mod_cast this

end w_arith.Roth_1.Positivity_1
