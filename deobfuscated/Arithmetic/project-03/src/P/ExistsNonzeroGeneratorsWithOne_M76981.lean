module

public import P.SquareCornerBounds_M42219

@[expose] public section

namespace Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section

lemma height_sum_le_pow {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → DifferentialHeightData} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, isi_100 D (f i) ≤ 2 ^ b) : isi_100 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  refine (differential_height_data_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have : (card ι : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  rw [card_univ, nsmul_eq_mul, pow_add]
  gcongr

lemma product_bound_le_pow_card_mul {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → DifferentialHeightData} (hb : ∀ i, isi_100 D (f i) ≤ 2 ^ b) :
    isi_100 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  refine (size_prod_le _ _).trans ((prod_le_prod₀ (fun i _ => matrix_norm_nonneg _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma height_mul_le_pow_add {D a b : ℕ} {u v : DifferentialHeightData} (hu : isi_100 D u ≤ 2 ^ a) (wed_100 : isi_100 D v ≤ 2 ^ b) :
    isi_100 D (u * v) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact nonarchimedean_matrix_mul_bound.trans (mul_le_mul hu wed_100 (matrix_norm_nonneg _ _) (by positivity))

lemma admissible_product_le_pow {D a : ℕ} {u v : DifferentialHeightData} (hu : isi_100 D u ≤ 2 ^ a) (wed_100 : is_admissible_scalar v) : isi_100 D (u * v) ≤ 2 ^ a :=
  height_mul_le_pow_add (b := 0) hu (by simpa using wed_100.exists_uniform_weight_power_bound)

lemma height_pow_bound_mono {D a b : ℕ} {u : DifferentialHeightData} (hu : isi_100 D u ≤ 2 ^ a) (h : a ≤ b) : isi_100 D u ≤ 2 ^ b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)

lemma admissible_scalar_height_bound {D a : ℕ} {u : DifferentialHeightData} (hu : is_admissible_scalar u) : isi_100 D u ≤ 2 ^ a :=
  hu.exists_uniform_weight_power_bound.trans (one_le_pow₀ one_le_two)

def exists_nonzero_generators_with_one (h : ℕ) : DifferentialHeightData := tripotent_period_estimate (Finsupp.single 0 (h : ℤ))

lemma generator_lie_support (h : ℕ) : LieSupportProjector 0 1 (exists_nonzero_generators_with_one h) := monomial_support_in_interval fun j hj => by
  have := Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega

lemma generator_norm_le {D : ℕ} (hD : 0 < D) (h : ℕ) : isi_100 D (exists_nonzero_generators_with_one h) ≤ 2 ^ (h / D + 1) := by
  have e : sum_nat_abs_coeff_le (Finsupp.single 0 (h : ℤ)) = h := by
    rw [sum_nat_abs_coeff_le, Finsupp.sum_single_index rfl, Int.natAbs_natCast]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [exists_nonzero_generators_with_one, weighted_norm_monomial, e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le

section line
variable {Γ Adj_101 O T normalization_eq tower_specialization_condition : Type} [Fintype Γ] [Fintype Adj_101] {B : ℕ} (e : Fin B → (Adj_101 ≃ O × T))
  {Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData} {Lr : Γ → tower_specialization_condition → Adj_101 → DifferentialHeightData} {ind_102 : Fin B → Γ × O × O → T → T → DifferentialHeightData}

lemma pullback_smul_left (w : DifferentialHeightData) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) :
    w * exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates = exists_branched_fibers_and_pullback e (fun γ x s => w * Ll γ x s) Lr ind_102 xl real_coordinates := by
  simp only [exists_branched_fibers_and_pullback, mul_sum, mul_assoc]

lemma lie_support_projector_pullback {i : ℕ} (e1 : ∀ γ x s, LieSupportProjector 0 i (Ll γ x s)) (e2 : ∀ γ x s, LieSupportProjector 0 i (Lr γ x s))
    (spe_100 : ∀ j z a b, LieSupportProjector 0 i (ind_102 j z a b)) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) : LieSupportProjector 0 i (exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates) :=
  LieSupportProjector.pol_100 fun _ _ => LieSupportProjector.pol_100 fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (LieSupportProjector.witt_filtration_finset_prod fun _ _ => spe_100 _ _ _ _)

lemma pullback_height_bound {D m g : ℕ} (n1 : ∀ γ x s, isi_100 D (Ll γ x s) ≤ 2 ^ m) (power_growth_estimate_of_le_pow : ∀ γ x s, isi_100 D (Lr γ x s) ≤ 2 ^ m)
    (polynomial_bound_by_sixth_power : ∀ j z a b, isi_100 D (ind_102 j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card Adj_101 ≤ 2 ^ g) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) :
    isi_100 D (exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have hs : card (Fin (B + 1) → Adj_101) ≤ 2 ^ (g * (B + 1)) := by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B + 1)
  refine height_pow_bound_mono (height_sum_le_pow hΓ fun γ => height_sum_le_pow hs fun sg =>
    height_mul_le_pow_add (height_mul_le_pow_add (n1 ..) (power_growth_estimate_of_le_pow ..)) (product_bound_le_pow_card_mul fun c => polynomial_bound_by_sixth_power ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line

section rw
variable {DifferentialGeneratingSystem : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma frame_kernel_comparison_comp {Φ Φ' : Z → T → T → DifferentialHeightData} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (r : Z' → Z) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((frame_kernel_comparison.combine_projector_height_bounds (m := 0) (A := Unit) (T' := Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928) fun _ _ _ => by simp).generating_system_reindex (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma diagonal_indicator_congr {f f' : Z → DifferentialHeightData} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (a b : T) => f z * algebraic_independent_of_adjoin_eq_top (a = b)) fun z a b => f' z * algebraic_independent_of_adjoin_eq_top (a = b) :=
  ((frame_kernel_comparison.combine_projector_height_bounds (m := 0) (A := Unit) (T' := T) H (fun _ a b _ => algebraic_independent_of_adjoin_eq_top (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) fun _ _ _ => by simpa using integral_bound_le_one _).generating_system_reindex
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma rank_add_le_2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma adjoint_generation_mono (DifferentialGeneratingSystem : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : DifferentialGeneratingSystem.ρ h i ≤ DifferentialGeneratingSystem.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

lemma square_corner_bounds_comp {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, congruent_at_prime (2 * k₀ / 2 ^ s) (algebraic_independent_of_adjoin_eq_top (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : SquareCornerBounds s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, congruent_at_prime (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : SquareCornerBounds s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, congruent_at_prime (2 * r / 2 ^ s) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y) := by
  obtain ⟨D₁, r₁, a₁, c₁⟩ := h₁
  obtain ⟨D₂, r₂, a₂, c₂⟩ := h₃
  have hr' : (k₀ : ℚ) + k₁ + 1 + k₂ ≤ r := by exact_mod_cast hr
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast rank_add_le_2 D₁ D₂
    linarith
  · have h2 : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (k₁ : ℚ) + k₂ ≤ 2 ^ r := by linarith [(Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)]
    calc |D₁ x y + D₂ x y| ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁ + k₂) * 2 ^ (h + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by ring
  · have c := ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).leading_term_add_of_vanish _)).trans
      ((c₂ x y).leading_term_add_of_vanish _)).leading_term_add_of_vanish (-A₄ x y)
    have e : (2 * k₀ / 2 ^ s + 2 * k₁ / 2 ^ s + 1 / 2 ^ s + 2 * k₂ / 2 ^ s : ℚ) ≤ 2 * r / 2 ^ s := by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring

lemma prime_congruence_error_bound {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, congruent_at_prime (2 * r / 2 ^ s) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (local_exponent_sum_sub_correction : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have acc' : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
  have h1 := card_le_rank_mul_log_aux A ha fun x y => (hc x y).mono (by
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ r * 2 ^ n := by positivity
    linarith)
  rw [hX, Nat.log_pow one_lt_two] at h1
  rw [hX, le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * 2 ^ Δ ≤ 2 ^ n * (R * (h + r + n + 9)) :=
    calc 2 ^ n * 2 ^ Δ ≤ A.rank * (h + 1 + r + n + 8) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 9) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 9) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
  exact local_exponent_sum_sub_correction.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

end
end Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
