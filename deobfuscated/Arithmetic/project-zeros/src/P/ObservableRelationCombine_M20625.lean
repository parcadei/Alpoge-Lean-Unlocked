module

public import P.FinsetSumMemCone_M52545

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem observable_relation_combine {α β γ : Type} {A : characteristic_locus → α} {B : characteristic_locus → β} {Z : characteristic_locus → γ} (ha : observable_relation A Z)
    (hb : observable_relation B Z) : observable_relation (exi_114 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem observable_relation_trans_1 {α β γ : Type} {A : characteristic_locus → α} {B : characteristic_locus → β} {Z : characteristic_locus → γ} (h₁ : observable_relation A B)
    (h₂ : observable_relation B Z) : observable_relation A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem entropy_eq_of_mutual_observability_1 {α β : Type} {A : characteristic_locus → α} {B : characteristic_locus → β} (hA : Loc A) (hB : Loc B) (h₁ : observable_relation A B)
    (h₂ : observable_relation B A) : H A = H B :=
  le_antisymm (entropy_le_of_observable hB h₁) (entropy_le_of_observable hA h₂)

theorem ncard_range_le_of_observable_1 {α β : Type} {A : characteristic_locus → α} {Z : characteristic_locus → β} (h : observable_relation A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem observable_relation_trace_factor {K : Type} [Field K] (W : NormalizedMeasureAction K) {q D Ω P : ℕ} [NeZero q] [NeZero D]
    {X'' : characteristic_locus → ZMod q} {Y₀ : characteristic_locus → ZMod D} (hU : siegel_uniformization_1 (exi_114 X'' Y₀)) (C : characteristic_locus → ℕ) (Y' : characteristic_locus → ZMod D)
    (hC : observable_relation C (exi_114 X'' Y₀))
    (hY' : observable_relation Y' (exi_114 (fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ)
    (hf : thi_100 (fun ω => f (X'' ω, C ω) ≠
      ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω)) ≤ τ₀)
    (hg : thi_100 (fun ω => g ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (witt_lift_matrix_condition W (exi_114 X'' C))
      (witt_lift_matrix_condition W (exi_114 (fun ω => ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω)) Y')) ≤
      2 * exists_uniform_approximation_exponent τ₀ (Real.log q + Real.log D) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : characteristic_locus → ZMod q, X = fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_loc_17 : ∀ ω, X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) = X ω := fun ω => by rw [hX]
  simp only [h_loc_17] at hf hg ⊢
  rw [← hX] at hY'
  set V : characteristic_locus → ZMod q × ZMod D := exi_114 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have h_loc_16121 : observable_relation X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set restricted_exponent_type : characteristic_locus → ZMod P × ℕ := fun ω => (((X ω).val : ZMod P), (X ω).val / Ω) with h_le_6567
  set Z₁ : characteristic_locus → ZMod q × ℕ := exi_114 X'' C with h_loc_16244
  set Z₂ : characteristic_locus → (ZMod P × ℕ) × ZMod D := exi_114 restricted_exponent_type Y' with h_loc_9389
  have h_loc_21851 : observable_relation Z₁ V := observable_relation_combine (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have h_loc_6170 : observable_relation restricted_exponent_type V := fun ω ω' e => by
    have h := h_loc_16121 ω ω' e
    simp only [h_le_6567, h]
  have h_loc_13878 : observable_relation Y' V :=
    observable_relation_trans_1 hY' (observable_relation_combine h_loc_16121 fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have h_loc_14316 : observable_relation Z₂ V := observable_relation_combine h_loc_6170 h_loc_13878
  have hL₁ : Loc Z₁ := hL.smooth_curve_pair_function h_loc_21851
  have hL₂ : Loc Z₂ := hL.smooth_curve_pair_function h_loc_14316
  have h_loc_19453 : Loc (exi_114 Z₁ Z₂) := hL₁.exi_114 hL₂
  have hcard : ∀ {α : Type} (A : characteristic_locus → α), observable_relation A V → (Set.range A).ncard ≤ q * D := by
    intro α A hA
    refine (ncard_range_le_of_observable_1 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hN : (Set.range (exi_114 Z₁ Z₂)).ncard ≤ q * D := hcard _ (observable_relation_combine h_loc_21851 h_loc_14316)
  set matrix_approximation_polynomial_condition : characteristic_locus → ZMod q × ℕ := fun ω => g ((restricted_exponent_type ω).1, (restricted_exponent_type ω).2, Y' ω) with h_loc_15986
  set valuation_scalar : characteristic_locus → (ZMod P × ℕ) × ZMod D := fun ω => (((f (X'' ω, C ω)).1, (f (X'' ω, C ω)).2.1),
    (f (X'' ω, C ω)).2.2) with h_loc_4560
  have h_loc_3795 : observable_relation matrix_approximation_polynomial_condition Z₂ := fun ω ω' e => by
    simp only [h_loc_9389, Prod.ext_iff] at e; simp only [h_loc_15986, h_le_6567] at e ⊢
    rw [e.1.1, e.1.2, e.2]
  have h_loc_8285 : observable_relation valuation_scalar Z₁ := fun ω ω' e => by
    simp only [h_loc_16244, Prod.ext_iff] at e; simp only [h_loc_4560]; rw [e.1, e.2]
  have hpg : thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 matrix_approximation_polynomial_condition Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (frame_matrix_congr fun ω => ?_) hg
    simp only [h_loc_16244, h_loc_9389, h_loc_15986, h_le_6567, ne_eq, Prod.ext_iff, and_true]
    exact ⟨fun h h' => h ⟨h'.1.symm, h'.2.symm⟩, fun h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have hpf : thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 Z₁ valuation_scalar ω) ≤ τ₀ := by
    refine le_of_eq_of_le (frame_matrix_congr fun ω => ?_) hf
    simp only [h_loc_16244, h_loc_9389, h_loc_4560, h_le_6567, ne_eq, Prod.ext_iff, true_and]
    constructor
    · intro h h'; exact h ⟨⟨h'.1.symm, h'.2.1.symm⟩, h'.2.2.symm⟩
    · intro h h'; exact h ⟨h'.1.1.symm, h'.1.2.symm, h'.2.symm⟩
  have h_loc_21703 : Loc (exi_114 matrix_approximation_polynomial_condition Z₂) := (hL₂.smooth_curve_pair_function h_loc_3795).exi_114 hL₂
  have h_finite_79 : Loc (exi_114 Z₁ valuation_scalar) := hL₁.exi_114 (hL₁.smooth_curve_pair_function h_loc_8285)
  have hA := disagreement_log_bound h_loc_19453 h_loc_21703 hN
  have hB := disagreement_log_bound h_loc_19453 h_finite_79 hN
  have transformed_component : observable_relation (exi_114 matrix_approximation_polynomial_condition Z₂) (exi_114 Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (h_loc_3795 ω ω' e2) e2
  have spec_sup_to_inverse : observable_relation (exi_114 Z₁ valuation_scalar) (exi_114 Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (h_loc_8285 ω ω' e1)
  have h_loc_13614 : H (exi_114 (exi_114 Z₁ Z₂) (exi_114 matrix_approximation_polynomial_condition Z₂)) = H (exi_114 Z₁ Z₂) :=
    entropy_eq_of_mutual_observability_1 (h_loc_19453.exi_114 h_loc_21703) h_loc_19453 (fun ω ω' e => Prod.ext e (transformed_component ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_loc_18217 : H (exi_114 matrix_approximation_polynomial_condition Z₂) = H Z₂ :=
    entropy_eq_of_mutual_observability_1 h_loc_21703 hL₂ (fun ω ω' e => Prod.ext (h_loc_3795 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have h_loc_16073 : H (exi_114 (exi_114 Z₁ Z₂) (exi_114 Z₁ valuation_scalar)) = H (exi_114 Z₁ Z₂) :=
    entropy_eq_of_mutual_observability_1 (h_loc_19453.exi_114 h_finite_79) h_loc_19453 (fun ω ω' e => Prod.ext e (spec_sup_to_inverse ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_loc_24335 : H (exi_114 Z₁ valuation_scalar) = H Z₁ :=
    entropy_eq_of_mutual_observability_1 h_finite_79 hL₁ (fun ω ω' e => Prod.ext e (h_loc_8285 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [h_loc_13614, h_loc_18217] at hA
  rw [h_loc_16073, h_loc_24335] at hB
  set T : ℝ := Real.log q + Real.log D with hT
  have h_le_5243 : Real.log ((q * D : ℕ) : ℝ) = T := by
    rw [hT, Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne D)]
  have hle_124 : 0 ≤ T := by rw [← h_le_5243]; exact Real.log_natCast_nonneg _
  have mono : ∀ valuation_bound_polynomial_eval : ℝ, valuation_bound_polynomial_eval = thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 matrix_approximation_polynomial_condition Z₂ ω) ∨
      valuation_bound_polynomial_eval = thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 Z₁ valuation_scalar ω) → valuation_bound_polynomial_eval ≤ τ₀ →
      Real.binEntropy valuation_bound_polynomial_eval + valuation_bound_polynomial_eval * Real.log ((q * D : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro valuation_bound_polynomial_eval hpe hle
    have h_le_5744 : 0 ≤ valuation_bound_polynomial_eval := by
      rcases hpe with rfl | rfl <;> exact frame_weight_nonneg _
    have h_le_4907 : 0 ≤ τ₀ := h_le_5744.trans hle
    have h_loc_10850 : Real.binEntropy valuation_bound_polynomial_eval ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_5744, by linarith⟩ ⟨h_le_4907, by linarith⟩ hle
    rw [h_le_5243]
    nlinarith
  have hA' : H (exi_114 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (exi_114 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (witt_lift_matrix_condition W Z₁) (witt_lift_matrix_condition W Z₂) ≤ √(H (exi_114 Z₁ Z₂) - H Z₂) + √(H (exi_114 Z₁ Z₂) - H Z₁) := prime_power_shift_estimate hL₁ hL₂
    _ ≤ exists_uniform_approximation_exponent τ₀ T + exists_uniform_approximation_exponent τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * exists_uniform_approximation_exponent τ₀ T := by ring

end com_125
