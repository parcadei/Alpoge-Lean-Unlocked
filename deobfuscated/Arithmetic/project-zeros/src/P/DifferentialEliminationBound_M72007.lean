module

public import P.RegularFamilyCardBound_M57271
public import P.NumField_Measure_M68519
public import P.DiscretizedProfile_M23841
public import P.SquareCornerBounds_M67794
public import P.LocalWeightStepFamily_M23283
public import P.EvalWeightedHomogeneousScale_M55214
public import P.ExistsDerivationOverAlgebraicExtension_M42796

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AdelicVolume_1

theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) : nonnegative_function_family_bound n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hanti m μ) (by positivity)
  · simp [hz m hm']

theorem uniform_bound_of_special_linear {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ}
    {n : ℕ} (hS : 100 ≤ S) {q Q : ℕ} [NeZero q] (h_loc_1783 : q ≤ Q) (h_loc_15676 : ContainsSpecialLinear_1 ω S n q)
    (exh_100 : (Fintype.card w.D : ℝ) * Real.log Q ≤ S) (σ : Type) [Fintype σ] [DecidableEq σ] :
    w.EncodingSizeBounds ω S n (fun _ : σ => q) ∧ w.EncodingSizeBounds ω S n (fun _ : σ => Q) := by
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_19535 : (q : ℝ) ≤ Q := by exact_mod_cast h_loc_1783
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_le_6587 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h1 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
    have h2 : (4 : ℝ) ≤ S ^ 60 := by
      have : (100 : ℝ) ≤ S ^ 60 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have : S ^ 80 = S ^ 20 * S ^ 60 := by ring
    rw [this]
    nlinarith [pow_nonneg hS0 20]
  have hP : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := fun P hP => by
    have hb := h_loc_15676 P hP
    have h_mem_1963 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    calc 4 * (P : ℝ) ^ n * S ^ 20 = (P : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h_le_6587 h_mem_1963
      _ ≤ q := by exact_mod_cast hb
  have hlq : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log tan_101 h_loc_19535) hd) exh_100
  exact ⟨fun _ => ⟨hlq, hP⟩, fun _ => ⟨exh_100, fun P hP' => (hP P hP').trans h_loc_19535⟩⟩

end AdelicVolume_1

set_option maxHeartbeats 800000

open Classical in
theorem differential_elimination_bound {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {S G : ℝ} (hreg : w.UltrafilterScale sc.ω S G) (extension_size_le : w.extension_set_of_finset ≤ sc.T)
    (hST : S ≤ sc.T) (h_lt_141 : sc.e ≤ S⁻¹ ^ 14) (h_le_5070 : sc.τ ≤ local_component_lifting S) {N k M r g : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (h_le_396 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4))
    (hcard : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S)
    (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_mem_156 : NumberFieldApproximationData sc.ω sc.n k f β₀ h η)
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_arg_5299 : c₀ ≤ 1) (h_arg_6810 : (c₀ : ℝ)⁻¹ ≤ S)
    {q : ℕ} [NeZero q] [NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g))] (h_loc_15676 : ContainsSpecialLinear_1 sc.ω S sc.n q)
    (exh_100 : (Fintype.card w.D : ℝ) * Real.log (q * ⌈S ^ 20⌉₊ ^ (2 * g)) ≤ S)
    {B e : ℝ} (he₀ : 0 ≤ e) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1) (hB : B + g * S ^ 46 ≤ G)
    (hB' : (2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) ≤ G) (τ : L ≃ₐ[ℚ] L)
    (hL : prime_weight_family_condition w sc.ω S sc.n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • indexed_sign_order (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) B e)
    {σ : Type} [Fintype σ] [DecidableEq σ] (h_loc_2624 : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g) ≃ σ)
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ ν, w.scaled_measure_family sc q (a ν)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), com_125.Cone.subspace_comparison (P : ℕ) sc.n
        (slice (2 ^ g) (64 * k) (indexed_sign_order (n := k) f h η r h (h_loc_2624.symm i.1).1.1
          (if i.2 = τ then (h_loc_2624.symm i.1).1.2 else Fin.rev (h_loc_2624.symm i.1).1.2)) (h_loc_2624.symm i.1).2)
        (a i.1 i.2) ≤ ρ ^ 2) :
    ∀ X : ∀ ν, characteristic_locus → mem_of_coordinate_extension w.D q, siegel_uniformization_1 (fun o ν => X ν o) →
      w.WeightedFiberEstimate (w.joint_coordinate_element J X) (S ^ 3 / c₀) ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) / c₀)
        (3 * ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) / c₀ + ρ + 1) := by
  classical
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_3767 : (0 : ℝ) < 64 * k := by linarith
  have h_loc_24499 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_loc_18292 : Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) = N * k * M * (r + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have h_le_1908 : Fintype.card σ = N * k * M * (r + 1) * 2 ^ g := by
    rw [← Fintype.card_congr h_loc_2624, Fintype.card_prod, h_loc_18292, Fintype.card_fin]
  have hg1 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_20812 : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hK0 (by linarith)) hcard
  have h_le_8845 : Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_loc_18292]
    calc N * k * M * (r + 1) * Fintype.card (L ≃ₐ[ℚ] L) =
        N * k * M * (r + 1) * 1 * Fintype.card (L ≃ₐ[ℚ] L) := by ring
      _ ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
        gcongr
        exact Nat.one_le_two_pow
  have h_loc_14191 : Fintype.card (σ × (L ≃ₐ[ℚ] L)) = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_le_1908]
  have h_loc_22783 : Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) =
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_loc_18292, Fintype.card_fin]
  have h_loc_13416 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S :=
    le_trans (by exact_mod_cast h_le_8845) h_loc_20812
  have h_loc_10511 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by rw [h_loc_14191]; exact h_loc_20812
  have h_loc_24852 : (Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_loc_22783]; exact h_loc_20812
  have h_loc_12568 : (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤ S := by
    have h1 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤
        ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by exact_mod_cast h_le_8845
    have h2 : (0 : ℝ) ≤ 2 ^ (g + 1) := by positivity
    calc (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L))
        ≤ 2 ^ (g + 1) * ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) := by ring
      _ ≤ S := hcard
  have h_mem_802 : 64 * (k : ℝ) ≤ S := by
    have hpos : 1 ≤ N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hM) (pow_pos (by norm_num) g)) h_loc_24499
    have h_le_3296 : k * (r + 1) ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
      calc k * (r + 1) = k * (r + 1) * 1 := by ring
        _ ≤ k * (r + 1) * (N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L)) := Nat.mul_le_mul_left _ hpos
        _ = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by ring
    have h_loc_9983 : ((k * (r + 1) : ℕ) : ℝ) * 2 ≤ S := by
      have : ((k * (r + 1) : ℕ) : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
        exact_mod_cast h_le_3296
      nlinarith
    rw [hr] at h_loc_9983
    push_cast at h_loc_9983
    nlinarith
  have h_loc_1783 : q ≤ q * ⌈S ^ 20⌉₊ ^ (2 * g) :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.ceil_pos.2 (pow_pos hS0 20)))
  have h_loc_10335 : (Fintype.card w.D : ℝ) * Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) ≤ S := by
    push_cast
    exact exh_100
  have h_loc_15316 := (AdelicVolume_1.uniform_bound_of_special_linear (w := w) (ω := sc.ω) (n := sc.n) h_loc_2220 h_loc_1783 h_loc_15676 h_loc_10335
    (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g))).1
  have h_loc_18101 := (AdelicVolume_1.uniform_bound_of_special_linear (w := w) (ω := sc.ω) (n := sc.n) h_loc_2220 h_loc_1783 h_loc_15676 h_loc_10335
    ((Fin N × Fin k × Fin M) × Fin (r + 1))).2
  have h_loc_2903 := (AdelicVolume_1.uniform_bound_of_special_linear (w := w) (ω := sc.ω) (n := sc.n) h_loc_2220 h_loc_1783 h_loc_15676 h_loc_10335 σ).1
  have h_loc_25213 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := fun P hP => by
    have hb := h_loc_15676 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_loc_21846 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
    have h_mem_1963 : (P : ℝ) ^ sc.n ≤ q := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
      calc (P : ℝ) ^ sc.n ≤ (P : ℝ) ^ sc.n * S ^ 80 := le_mul_of_one_le_right this h_loc_21846
        _ ≤ q := by exact_mod_cast hb
    have hl : (sc.n : ℝ) * Real.log P ≤ Real.log q := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_mem_1963
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg tangent_size_one_of_height_axioms
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
    have hdi_100 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log tan_101 (by exact_mod_cast h_loc_1783)) (Nat.cast_nonneg _)) h_loc_10335
    nlinarith
  let A : Nat.Primes → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ ν => indexed_sign_order (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)
  have hAst : ∀ P ∈ sc.ω.S, ∀ i, nonnegative_function_family_bound sc.n (A P i) ∧ ∀ m μ, (A P i m μ : ℝ) ≤ 51 * k :=
    fun P hP i => AdelicVolume_2.prime_coordinate_estimate w.exists_int_of_linear_tests h_mem_156 hk hr hP i.1.1 _
  have h_le_13 : prime_family_estimate sc.ω S sc.n A :=
    ⟨fun P hP => ⟨fun i => (hAst P hP i).1, fun i m μ => ((hAst P hP i).2 m μ).trans (by linarith)⟩,
      h_loc_13416, h_loc_25213⟩
  have h_mem_365 : ∀ P ∈ sc.ω.S, ∀ i m μ, (A P i m μ : ℝ) ≤ 64 * k :=
    fun P hP i m μ => ((hAst P hP i).2 m μ).trans (by linarith)
  have h_loc_10116 : ∀ _α : (Fin N × Fin k × Fin M) × Fin (r + 1), ∀ P ∈ sc.ω.S,
      (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ q := fun _ P hP => by
    have hb := h_loc_15676 P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_ne_zero_1186 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
    have h_loc_4999 : (1 : ℝ) ≤ (P : ℝ) ^ sc.n := one_le_pow₀ hP1
    have h_loc_21846 : S ^ 80 ≤ (q : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) h_loc_4999) hb
    have h_le_2059 : S ≤ S ^ 80 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hq' : (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_loc_1783
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp 1 ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h_loc_12726 : 1 ≤ Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) parabolic_lie_automorphism_exp_of_nilpotent_ad
    have h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ S :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_12726) h_loc_10335
    calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ S * (P : ℝ) ^ sc.n * S ^ 20 := by gcongr
      _ = (P : ℝ) ^ sc.n * S ^ 21 := by ring
      _ ≤ (P : ℝ) ^ sc.n * S ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_ne_zero_1186
      _ ≤ q := hb
  have h_loc_3728 := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.prime_weight_family_condition.regular_family_card_bound (Θ := 64 * (k : ℝ)) (n := sc.n) (g := g) hreg h_le_396 (by linarith) h_mem_802
    (σ := (Fin N × Fin k × Fin M) × Fin (r + 1)) h_loc_12568 (q := fun _ => q)
    (q₁ := fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) (fun _ => rfl) h_loc_15316 h_loc_18101 h_loc_10116 (a := A) h_le_13 h_mem_365 hc₀ h_arg_5299 hB he hL
  let s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i =>
    slice (2 ^ g) (64 * k) (A P ((h_loc_2624.symm i.1).1, i.2)) (h_loc_2624.symm i.1).2
  have hs : prime_family_estimate sc.ω S sc.n s :=
    ⟨fun P hP => ⟨fun i => (AdelicVolume_2.slice_nonneg_and_le_one (hAst P hP ((h_loc_2624.symm i.1).1, i.2)).1 (2 ^ g) h_le_3767 _).1,
      fun i m μ => by
        have := (AdelicVolume_2.slice_nonneg_and_le_one (hAst P hP ((h_loc_2624.symm i.1).1, i.2)).1 (2 ^ g) h_le_3767 (h_loc_2624.symm i.1).2).2 m μ
        have h1 : ((s P i m μ : ℝ≥0) : ℝ) ≤ 1 := by simp only [s]; exact_mod_cast this
        linarith⟩, h_loc_10511, h_loc_25213⟩
  have lie_bracket_eq_zero_of_ne : 0 ≤ (2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S :=
    add_nonneg (mul_nonneg (div_nonneg (by positivity) h_le_3767.le) (add_nonneg he₀ (div_nonneg (by positivity) hS0.le)))
      (one_div_nonneg.2 hS0.le)
  have hM : prime_weight_family_condition w sc.ω S sc.n (fun P i => c₀ • s P i) (fun _ : σ => q)
      ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46)) ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) := by
    intro X hX
    have h_le_5730 : siegel_uniformization_1 (fun o α => X α o) := by convert hX
    let X' : ∀ i : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g), characteristic_locus → mem_of_coordinate_extension w.D q := fun i => X (h_loc_2624 i)
    have hX' : siegel_uniformization_1 fun o i => X' i o :=
      Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_5730 (Equiv.arrowCongr h_loc_2624.symm (Equiv.refl _))
    have h1 := h_loc_3728 X' (by convert hX')
    have hst : prime_family_estimate sc.ω S sc.n (fun P (i : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) ×
        (L ≃ₐ[ℚ] L)) m μ => c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2))) := by
      refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, h_loc_24852, h_loc_25213⟩
      · convert AdelicVolume_1.family_bound_smul_of_le (AdelicVolume_2.slice_nonneg_and_le_one (hAst P hP (i.1.1, i.2)).1 (2 ^ g) h_le_3767 i.1.2).1 c₀
          using 1
        funext m μ
        simp only [slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · have h2 : c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) ≤ 1 :=
          mul_le_one' h_arg_5299 (min_le_left _ _)
        have h3 : ((c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) : ℝ≥0) : ℝ)
            ≤ 1 := by exact_mod_cast h2
        linarith
    letI : DecidableEq (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) :=
      fun a b => Classical.propDecidable (a = b)
    have h2 := FlatUltrafilterModel.prime_weight_estimate_1.exists_integral_reindexing hst h1 (Equiv.prodCongr h_loc_2624 (Equiv.refl (L ≃ₐ[ℚ] L)))
    convert h2 using 1
    · funext P i
      obtain ⟨α, τ'⟩ := i
      funext m μ
      simp only [Function.comp, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Prod.map, id, s, slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · funext i o
      obtain ⟨α, τ'⟩ := i
      have hx : X (h_loc_2624 (h_loc_2624.symm α)) = X α := by rw [Equiv.apply_symm_apply]
      show τ' • w.conjugate_integer_family 1 (X α) o = τ' • w.conjugate_integer_family 1 (X (h_loc_2624 (h_loc_2624.symm α))) o
      rw [hx]
  exact ExtendedRiemannHypothesis_1.DiscreteScaleBounds.prime_weight_family_condition.exit hreg extension_size_le hST h_lt_141 h_le_5070 (σ := σ) (q := fun _ => q) h_loc_2903 J hc₀ h_arg_5299 h_arg_6810 h_loc_10511
    (s := s) hs hB' lie_bracket_eq_zero_of_ne hρ hd hM

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
