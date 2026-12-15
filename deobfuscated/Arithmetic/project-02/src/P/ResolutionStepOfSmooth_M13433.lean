module
public import P.ExistsIteratedArithmeticBounds_M50425
public import P.IterateBoundOfPolynomialGrowth_M98087

@[expose] public section

noncomputable section

open NumberField Module
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1.symplectic_positivity_condition

def dimension_degree_condition (m d c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E],
      finrank K E = m → ∀ (N : InfinitePlaceSeminorms K E) (M : Submodule (𝓞 K) E), M.FG → Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (u : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        WeightedLatticeBasis N M u lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c

theorem dimension_degree_condition.resolution_step_of_smooth {G : ℕ → ℕ} (hG : Num_100 G) {m d c : ℕ} (hm : m ≤ c) (hd : d ≤ c)
    (h : dimension_degree_condition m d c) : dimension_degree_condition (m + 1) d (G^[18] c) := by
  have hdc := hd
  have parabolic_automorphism_and_mul_inv := hm
  have hc' := h
  have h_loc_124 : d ≤ G^[6] c := hG.hei_100 6 hdc
  have h_loc_20933 : m ≤ G^[6] c := hG.hei_100 6 parabolic_automorphism_and_mul_inv
  have h_loc_21023 : c ≤ G^[6] c := hG.hei_100 6 le_rfl
  unfold dimension_degree_condition at hc' ⊢
  intro K _ _ hd E _ _ _ _ _ hE N M hFG hlo_136
  have hD := one_le_abs_discr K
  set D : ℝ := ((discr K).natAbs : ℝ) with h_arg_1973
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨f, hfM, eq_zero_of_rat_mul_integral, lam, homogeneous_pred, h_le_7658, stable_subspace_of_commuting_span⟩ := 
    linear_independence_norm_bound_1 number_field_integrality_criterion_1 K E N M hFG hlo_136 hnt
  obtain ⟨I, I₁, h_arg_3391, hI₁, hnorm, hint⟩ := number_field_integrality_tests number_field_integrality_criterion_1 K E M f hFG hfM eq_zero_of_rat_mul_integral
  obtain ⟨h_arg_3605, h_loc_19390⟩ := 
    number_field_ideal_tests number_field_ideal_measure K E N M f lam I I₁ eq_zero_of_rat_mul_integral homogeneous_pred h_arg_3391 hnorm h_le_7658 stable_subspace_of_commuting_span
  obtain ⟨N', tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := number_field_submodule_bound K E N f
  have hle_121 : finrank K (E ⧸ Submodule.span K {f}) = m := by
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
    rw [finrank_span_singleton eq_zero_of_rat_mul_integral, hE] at h1
    omega
  have h_loc_6560 : (quotient_lattice M f).FG := hFG.map _
  have h_loc_12334 :
      Submodule.span K (quotient_lattice M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
    have hcoe : (quotient_lattice M f : Set (E ⧸ Submodule.span K {f})) =
        (Submodule.span K {f}).mkQ '' (M : Set E) := by
      simp [quotient_lattice]
    rw [hcoe, Submodule.span_image, hlo_136, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨ι, hι, b', h_loc_24045, I', C', h_loc_13533, h_le_2822, h_le_162, h_arg_5333⟩ :=
    hc' K hd (E ⧸ Submodule.span K {f}) hle_121 N' (quotient_lattice M f) h_loc_6560 h_loc_12334
  obtain ⟨h_arg_6222, h_lt_96, h_arg_5119, hint', h_arg_5817, h_arg_180⟩ := h_loc_13533
  obtain ⟨κ, h_le_1469, h_le_1871, h_loc_13004, h_le_4083⟩ := exists_iterated_arithmetic_bounds hG (i := 0) (b := c) K (by rw [hd]; exact hdc)
  rw [hd] at h_le_4083
  have hcard : Fintype.card ι = m := by
    rw [← hle_121, Module.finrank_eq_card_basis b']
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_arg_12045, h_le_6898, h_loc_23888⟩ := intermediate_field_absolute_value_tests K E N M f κ N' b' h_loc_13004 hfM eq_zero_of_rat_mul_integral rat_norm_inv_two_le_one h_arg_6222
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
  have hei_109 : ∀ a, lam ≤ 8 * Q * C' * h_loc_24045 a := by
    intro a
    have h_mem_1607 : b (some a) ∈ M := h_le_6898 _
    have hsn : b (some a) ∉ Submodule.span K {f} := by
      intro hmem
      have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [h_arg_12045 a] at this
      exact b'.ne_zero a this
    choose t ht using fun w => rat_norm_inv_two_le_one w (b (some a))
    obtain ⟨w, hw⟩ := number_field_submodule_tests K E N M Q f lam h_le_4083 hfM h_le_7658 stable_subspace_of_commuting_span (b (some a)) h_mem_1607 hsn t
    have ht := ht w
    rw [h_arg_12045 a] at ht
    have height_linear_forms_le := (h_arg_5817 a w).2
    have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    nlinarith
  have h_loc_24617 : (0 : ℝ) ≤ C' := by linarith
  have h_loc_8506 : (0 : ℝ) ≤ κ := by linarith
  set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
  have h_le_1023 : 1 ≤ C'' := by
    have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
    nlinarith
  have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_loc_24045 a := by
    intro a w
    have h1 := h_loc_23888 a w
    have h2 := (h_arg_5817 a w).2
    have h3 := h_le_7658 w
    have h4 := hei_109 a
    have hla := h_lt_96 a
    calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
      _ ≤ 2 * (C' * h_loc_24045 a) + κ * lam := by gcongr
      _ ≤ 2 * (C' * h_loc_24045 a) + κ * (8 * Q * C' * h_loc_24045 a) := by gcongr
      _ = C'' * h_loc_24045 a := by rw [hC'']; ring
  set δ : ℝ := 2 ^ d * D with hδ
  have hδ1 : 1 ≤ δ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  rw [hd] at h_arg_3605 h_loc_19390
  subst analytic_polynomial_condition_of_special_linear
  have h_loc_16134 := absolute_value_submodule_tests K E N b N' b' h_loc_24045 lam δ C' C'' tangent_size_one_of_height_axioms h_arg_12045 h_lt_96 homogeneous_pred h_loc_24617 (by linarith)
    h_arg_180 h_loc_19390 hlift
  have h_loc_398 := number_field_integral_bound_5 K E M b b' I₁ I' h_le_6898 h_arg_12045 (fun a ha => hint a ((h_arg_3391 a).2 ha)) hint'
  rw [hcard] at h_loc_16134
  set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_loc_13171
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_le_5729 : δ ≤ C := by
    have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
    nlinarith
  have integral_finset : 1 ≤ C := le_trans hδ1 h_le_5729
  have h_loc_10275 : ∀ a : ι, C' * C'' ≤ C := by
    intro a
    have hm1 : (1 : ℝ) ≤ m := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [hcard] at this
      exact_mod_cast this
    have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
      have : 0 ≤ C' * C'' := by positivity
      nlinarith
    have h2 : (m : ℝ) * C' * C'' ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    linarith
  have h_loc_15639 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [h_loc_10275 a]
  have h_loc_23263 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [h_loc_10275 a]
  have hN := N.nonneg_of_invariant_approximation
  have hcs := iterate_bound_of_polynomial_growth hG (i := 6) (h_loc_9676 := G^[6] c) h_loc_124 h_loc_20933 le_rfl h_loc_21023
    (Int.natAbs_pos.mpr (discr_ne_zero K)) h_le_1469 h_le_1871 h_le_2822 h_arg_5333
  refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_loc_24045, I₁ * I', C,
    ⟨h_le_6898, ?_, ?_, ?_, ?_, ?_⟩, integral_finset, ?_, ?_⟩
  · rintro (_ | a)
    · exact homogeneous_pred
    · exact h_lt_96 a
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · exact h_loc_398
  · rintro (_ | a) w
    · refine ⟨?_, ?_⟩
      · change lam / C ≤ N.toFun w (b none)
        rw [div_le_iff₀ (by linarith)]
        have h1 := h_loc_19390 w
        have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
          mul_le_mul_of_nonneg_right h_le_5729 (hN _ _)
        linarith
      · change N.toFun w (b none) ≤ C * lam
        have h1 := h_le_7658 w
        have h2 : lam ≤ C * lam := le_mul_of_one_le_left homogeneous_pred.le integral_finset
        linarith
    · refine ⟨?_, ?_⟩
      · change h_loc_24045 a / C ≤ N.toFun w (b (some a))
        have h1 := (h_arg_5817 a w).1
        have h2 := tangent_size_one_of_height_axioms w (b (some a))
        rw [h_arg_12045 a] at h2
        have h3 : h_loc_24045 a / C ≤ h_loc_24045 a / C' :=
          div_le_div_of_nonneg_left (h_lt_96 a).le (by linarith) (h_loc_15639 a)
        linarith
      · change N.toFun w (b (some a)) ≤ C * h_loc_24045 a
        exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (h_loc_23263 a) (h_lt_96 a).le)
  · rintro (_ | a) w s
    · exact (h_loc_16134 w s).1
    · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_loc_24045 a
      have h1 := (h_loc_16134 w s).2 a
      have h2 : C' * N.toFun w s / h_loc_24045 a ≤ C * N.toFun w s / h_loc_24045 a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_loc_15639 a) (hN w s)) (h_lt_96 a).le
      linarith
  · have h := hcs.2
    have h_loc_16157 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
    have h_loc_1277 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul h_arg_3605 h_le_162 h_loc_1277 (by positivity)) h
  · have h := hcs.1
    exact h

end w_arith.scalar_extension_condition_1.symplectic_positivity_condition
