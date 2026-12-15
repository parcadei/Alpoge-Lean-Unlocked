module

public import P.DependsOnSinglePrimeIndex_M11481

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueSums

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem measure_lift_add_error_le {X : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    thi_100 (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using uniform_probability_le_of_card hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (card_carry_pairs_le q (V ω)).trans (hb ω)

theorem expect_shift_eq_interval_average {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    thi_100 (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), thi_100 fun ω => P (Z ω) a :=
  (expectation_eq_average_constant hX hi fun z x => P z (x.val + c)).trans (zmod_expectation_eq_interval q c fun a => thi_100 fun ω => P (Z ω) a)

theorem residue_probability_eq_average {E : characteristic_locus → ZMod m} {K : characteristic_locus → ZMod k} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 (exi_114 E K)) (hi : Indep (exi_114 E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : thi_100 (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), thi_100 fun ω => P (Z ω) a :=
  (expectation_eq_average_constant hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (expectation_residue_product m k c fun a => thi_100 fun ω => P (Z ω) a)

theorem exists_indep_uniform_split (hk : q / m = k) {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X Z) :
    ∃ (E : characteristic_locus → ZMod m) (K : characteristic_locus → ZMod k), siegel_uniformization_1 (exi_114 E K) ∧ Indep (exi_114 E K) Z ∧
      thi_100 (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, h_integrable_60⟩ := exists_independent_subset_rank_bound (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := exists_residue_approximation_reindex (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := expect_shift_eq_interval_average hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := residue_probability_eq_average (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW h_integrable_60 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((abs_average_sub_le_card_ratio (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => frame_weight_nonneg _) fun _ => event_weight_le_one _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (prime_power_lift_condition_reindex g W ω).1, fun ω => (prime_power_lift_condition_reindex g W ω).2, hW.prime_power_lift_condition_reindex g, hg ▸ h_integrable_60.prime_power_lift_condition_reindex g, ?_⟩
  exact (frame_matrix_congr fun _ => ne_comm).trans_le hτ

theorem exists_subquotient_order_hom (hm : m ≤ q) {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X Z) :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E Z ∧ thi_100 (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_loc_24041, hτ⟩ := exists_indep_uniform_split (m := m) rfl hX hi
  refine ⟨E, (uniform_pair_iff.1 hE).1, indep_of_observable_left h_loc_24041 fun _ _ e => congrArg Prod.fst e,
    complement_bound_mono hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem exists_siegel_uniformization_1 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : characteristic_locus → ZMod q} {Y : characteristic_locus → ZMod r}
    (h : siegel_uniformization_1 (exi_114 X Y)) : ∃ (E : characteristic_locus → ZMod Q) (Y' : characteristic_locus → ZMod r) (K : characteristic_locus → ZMod k),
      siegel_uniformization_1 (exi_114 E Y') ∧ siegel_uniformization_1 K ∧ Indep K (exi_114 E Y') ∧
      thi_100 (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      thi_100 (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨E, K, h_loc_3842, h_arg_547, hτ⟩ := exists_indep_uniform_split hk hX hi
  obtain ⟨hE, hK, h_arg_7794⟩ := uniform_pair_iff.1 h_loc_3842
  obtain ⟨hY', h_arg_9965⟩ := h_arg_547.symm.finite_polynomial_system_estimate hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := measure_lift_add_error_le (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (indep_of_observable_relation h_arg_547.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    uniform_pair_iff.2 ⟨hE, hY', (indep_of_observable_relation h_arg_9965 fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indep_of_observable_relation (h_arg_9965.indep_pair_reassoc h_arg_7794).1.symm fun _ _ e => congrArg Prod.swap e,
    (measure_le_add_of_cover fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section parameter_pair_condition
variable {A B Q : ℕ} [NeZero Q] {X : characteristic_locus → ZMod (2 * A + 1)} {Y : characteristic_locus → ZMod (2 * B + 1)}

open Classical in
theorem interval_probability_error_bound (hk : (2 * A + 1) / Q = k) (h : siegel_uniformization_1 (exi_114 X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |thi_100 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := exists_siegel_uniformization_1 hk h
  have mab_100 := (abs_prob_sub_le_prob_ne _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := residue_probability_eq_average hE (indep_const_of_loc hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, thi_100 (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [thi_100, ha]
  simp only [ind] at law
  rw [law, frame_matrix_congr (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at mab_100
  exact (abs_sub_le _ _ _).trans (add_le_add mab_100 (expectation_interval_difference (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem exists_residue_coupling (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : siegel_uniformization_1 (exi_114 X Y)) :
    ∃ E : characteristic_locus → ZMod m, siegel_uniformization_1 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      thi_100 (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := exists_siegel_uniformization_1 hk h
  obtain ⟨E₂, h_loc_11752, hi₂, hτ₂⟩ := exists_subquotient_order_hom hm hK hi
  obtain ⟨h_loc_13482, hi₃⟩ := hi₂.finite_polynomial_system_estimate h_loc_11752 fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', hle_121, hi', hτ'⟩ := exists_independent_coupling (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) h_loc_13482
    (indep_of_observable_relation hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', hle_121, hi', hτ'.trans (add_le_add ((measure_le_add_of_cover fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (complement_bound_mono hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem shear_probability_error_le (h : siegel_uniformization_1 (exi_114 X Y)) (v : ℤ) : ∃ g : residue_coordinate_space,
    thi_100 (fun ω => prime_power_lift_condition_reindex g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨g, h_le_6348, h_loc_2516⟩ := exists_reindex_of_indep hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := measure_lift_add_error_le (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (indep_of_observable_relation hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, complement_bound_mono hw fun ω e => ?_⟩
  have residue_coordinate_1 : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun h_le_6348 ω
  have split_variable_equiv : Y (g.1.symm ω) = Y ω := congrFun h_loc_2516 ω
  simp only [Function.comp, residue_coordinate_1, split_variable_equiv, e]
  ring_nf
end parameter_pair_condition

end Ari_102.PrimeLocalAnalysis.ResidueSums
