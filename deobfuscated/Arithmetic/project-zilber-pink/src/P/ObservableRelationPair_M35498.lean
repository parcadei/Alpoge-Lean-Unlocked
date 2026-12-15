module
public import P.BasisCoordinatesMod_M45971
public import P.FinsetSumMemCone_M52545

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem observable_relation_pair_2 {α β γ : Type} {A : characteristic_locus → α} {B : characteristic_locus → β} {Z : characteristic_locus → γ} (ha : observable_relation A Z)
    (hb : observable_relation B Z) : observable_relation (exi_114 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem observable_relation_trans_2 {α β γ : Type} {A : characteristic_locus → α} {B : characteristic_locus → β} {Z : characteristic_locus → γ} (h₁ : observable_relation A B)
    (h₂ : observable_relation B Z) : observable_relation A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem entropy_eq_of_mutual_observability {α β : Type} {A : characteristic_locus → α} {B : characteristic_locus → β} (hA : Loc A) (hB : Loc B) (h₁ : observable_relation A B)
    (h₂ : observable_relation B A) : H A = H B :=
  le_antisymm (entropy_le_of_observable hB h₁) (entropy_le_of_observable hA h₂)

theorem ncard_range_le_of_observable {α β : Type} {A : characteristic_locus → α} {Z : characteristic_locus → β} (h : observable_relation A Z)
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

theorem coordinate_extension_observable {K : Type} [Field K] (W : NormalizedMeasureAction K) {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (π : O) {q polynomial_ideal_point_set_condition Ω : ℕ} [NeZero q] [NeZero polynomial_ideal_point_set_condition]
    {X'' : characteristic_locus → mem_of_coordinate_extension D q} {Y₀ : characteristic_locus → mem_of_coordinate_extension D polynomial_ideal_point_set_condition} (hU : siegel_uniformization_1 (exi_114 X'' Y₀)) (C : characteristic_locus → ℕ) (Y' : characteristic_locus → mem_of_coordinate_extension D polynomial_ideal_point_set_condition)
    (hC : observable_relation C (exi_114 X'' Y₀))
    (hY' : observable_relation Y' (exi_114 (fun ω => X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω))) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : mem_of_coordinate_extension D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition) (g : ((O ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition → mem_of_coordinate_extension D q × ℕ)
    (hf : thi_100 (fun ω => f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)))),
        optional_coordinate_row Ω (X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : thi_100 (fun ω => g ((Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)))),
        optional_coordinate_row Ω (X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (witt_lift_matrix_condition W (exi_114 X'' C))
      (witt_lift_matrix_condition W (exi_114 (fun ω => (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)))),
        optional_coordinate_row Ω (X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω))))) Y')) ≤
      2 * exists_uniform_approximation_exponent τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log polynomial_ideal_point_set_condition) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : characteristic_locus → mem_of_coordinate_extension D q, X = fun ω => X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)) := ⟨_, rfl⟩
  have h_loc_17 : ∀ ω, X'' ω - basis_coordinates_mod b q (π * exists_uniform_adjoint_residual_bound b (Y₀ ω)) = X ω := fun ω => by rw [hX]
  simp only [h_loc_17] at hf hg ⊢
  rw [← hX] at hY'
  set V : characteristic_locus → mem_of_coordinate_extension D q × mem_of_coordinate_extension D polynomial_ideal_point_set_condition := exi_114 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have h_loc_16121 : observable_relation X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set restricted_exponent_type : characteristic_locus → (O ⧸ 𝔫) × (D → ℕ) := fun ω => (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (X ω)), optional_coordinate_row Ω (X ω)) with h_le_6567
  set Z₁ : characteristic_locus → mem_of_coordinate_extension D q × ℕ := exi_114 X'' C with h_loc_16244
  set Z₂ : characteristic_locus → ((O ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition := exi_114 restricted_exponent_type Y' with h_loc_9389
  have h_loc_21851 : observable_relation Z₁ V :=
    observable_relation_pair_2 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have h_loc_6170 : observable_relation restricted_exponent_type V := fun ω ω' e => by
    have h := h_loc_16121 ω ω' e
    simp only [h_le_6567, h]
  have h_loc_13878 : observable_relation Y' V :=
    observable_relation_trans_2 hY' (observable_relation_pair_2 h_loc_16121 fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have h_loc_14316 : observable_relation Z₂ V := observable_relation_pair_2 h_loc_6170 h_loc_13878
  have hL₁ : Loc Z₁ := hL.smooth_curve_pair_function h_loc_21851
  have hL₂ : Loc Z₂ := hL.smooth_curve_pair_function h_loc_14316
  have h_loc_19453 : Loc (exi_114 Z₁ Z₂) := hL₁.exi_114 hL₂
  set N : ℕ := q ^ Fintype.card D * polynomial_ideal_point_set_condition ^ Fintype.card D with h_loc_22791
  have hcard : ∀ {α : Type} (A : characteristic_locus → α), observable_relation A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (ncard_range_le_of_observable hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN : (Set.range (exi_114 Z₁ Z₂)).ncard ≤ N := hcard _ (observable_relation_pair_2 h_loc_21851 h_loc_14316)
  set matrix_approximation_polynomial_condition : characteristic_locus → mem_of_coordinate_extension D q × ℕ := fun ω => g (Z₂ ω) with h_loc_15986
  set valuation_scalar : characteristic_locus → ((O ⧸ 𝔫) × (D → ℕ)) × mem_of_coordinate_extension D polynomial_ideal_point_set_condition := fun ω => f (Z₁ ω) with h_loc_4560
  have h_loc_3795 : observable_relation matrix_approximation_polynomial_condition Z₂ := fun ω ω' e => by
    show g (Z₂ ω) = g (Z₂ ω')
    rw [e]
  have h_loc_8285 : observable_relation valuation_scalar Z₁ := fun ω ω' e => by
    show f (Z₁ ω) = f (Z₁ ω')
    rw [e]
  have hpg : thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 matrix_approximation_polynomial_condition Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (frame_matrix_congr fun ω => ?_) hg
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (matrix_approximation_polynomial_condition ω, Z₂ ω) by rw [show matrix_approximation_polynomial_condition ω = Z₁ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').1.symm
  have hpf : thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 Z₁ valuation_scalar ω) ≤ τ₀ := by
    refine le_of_eq_of_le (frame_matrix_congr fun ω => ?_) hf
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (Z₁ ω, valuation_scalar ω) by rw [show valuation_scalar ω = Z₂ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').2.symm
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
    entropy_eq_of_mutual_observability (h_loc_19453.exi_114 h_loc_21703) h_loc_19453 (fun ω ω' e => Prod.ext e (transformed_component ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_loc_18217 : H (exi_114 matrix_approximation_polynomial_condition Z₂) = H Z₂ :=
    entropy_eq_of_mutual_observability h_loc_21703 hL₂ (fun ω ω' e => Prod.ext (h_loc_3795 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have h_loc_16073 : H (exi_114 (exi_114 Z₁ Z₂) (exi_114 Z₁ valuation_scalar)) = H (exi_114 Z₁ Z₂) :=
    entropy_eq_of_mutual_observability (h_loc_19453.exi_114 h_finite_79) h_loc_19453 (fun ω ω' e => Prod.ext e (spec_sup_to_inverse ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_loc_24335 : H (exi_114 Z₁ valuation_scalar) = H Z₁ :=
    entropy_eq_of_mutual_observability h_finite_79 hL₁ (fun ω ω' e => Prod.ext e (h_loc_8285 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [h_loc_13614, h_loc_18217] at hA
  rw [h_loc_16073, h_loc_24335] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log polynomial_ideal_point_set_condition with hT
  have h_le_5243 : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, h_loc_22791, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne polynomial_ideal_point_set_condition)), Real.log_pow, Real.log_pow]
  have mono : ∀ valuation_bound_polynomial_eval : ℝ, valuation_bound_polynomial_eval = thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 matrix_approximation_polynomial_condition Z₂ ω) ∨
      valuation_bound_polynomial_eval = thi_100 (fun ω => exi_114 Z₁ Z₂ ω ≠ exi_114 Z₁ valuation_scalar ω) → valuation_bound_polynomial_eval ≤ τ₀ →
      Real.binEntropy valuation_bound_polynomial_eval + valuation_bound_polynomial_eval * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro valuation_bound_polynomial_eval hpe hle
    have h_le_5744 : 0 ≤ valuation_bound_polynomial_eval := by
      rcases hpe with rfl | rfl <;> exact frame_weight_nonneg _
    have h_le_4907 : 0 ≤ τ₀ := h_le_5744.trans hle
    have h_loc_10850 : Real.binEntropy valuation_bound_polynomial_eval ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_5744, by linarith⟩ ⟨h_le_4907, by linarith⟩ hle
    have adj_101 : 0 ≤ T := by rw [← h_le_5243]; exact Real.log_natCast_nonneg _
    rw [h_le_5243]
    nlinarith
  have hA' : H (exi_114 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (exi_114 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (witt_lift_matrix_condition W Z₁) (witt_lift_matrix_condition W Z₂) ≤ √(H (exi_114 Z₁ Z₂) - H Z₂) + √(H (exi_114 Z₁ Z₂) - H Z₁) := prime_power_shift_estimate hL₁ hL₂
    _ ≤ exists_uniform_approximation_exponent τ₀ T + exists_uniform_approximation_exponent τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * exists_uniform_approximation_exponent τ₀ T := by ring

end com_125.Field
