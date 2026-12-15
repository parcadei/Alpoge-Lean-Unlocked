module
public import P.SquareCornerBounds_M42219
import P.NonnegOfInvariantApproximation_M55494

@[expose] public section

namespace Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section

lemma height_sum_le_pow {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → DifferentialHeightData} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, isi_100 D (f i) ≤ 2 ^ b) : isi_100 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (differential_height_data_sum_le _ _).trans (sum_size_le_pow_two ha hb)

lemma product_bound_le_pow_card_mul {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → DifferentialHeightData} (hb : ∀ i, isi_100 D (f i) ≤ 2 ^ b) :
    isi_100 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc isi_100 D (∏ i, f i) ≤ ∏ i, isi_100 D (f i) := size_prod_le _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => matrix_norm_nonneg _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma height_mul_le_pow_add {D a b : ℕ} {u v : DifferentialHeightData} (hu : isi_100 D u ≤ 2 ^ a) (wed_100 : isi_100 D v ≤ 2 ^ b) :
    isi_100 D (u * v) ≤ 2 ^ (a + b) := by
  exact PolynomialEliminationData.height_mul_le_pow_add hu wed_100

lemma admissible_product_le_pow {D a : ℕ} {u v : DifferentialHeightData} (hu : isi_100 D u ≤ 2 ^ a) (wed_100 : is_admissible_scalar v) : isi_100 D (u * v) ≤ 2 ^ a := by
  exact nonarchimedean_matrix_mul_bound.trans (by simpa using mul_le_mul hu wed_100.exists_uniform_weight_power_bound (matrix_norm_nonneg _ _) (by positivity))

lemma height_pow_bound_mono {D a b : ℕ} {u : DifferentialHeightData} (hu : isi_100 D u ≤ 2 ^ a) (h : a ≤ b) : isi_100 D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma admissible_scalar_height_bound {D a : ℕ} {u : DifferentialHeightData} (hu : is_admissible_scalar u) : isi_100 D u ≤ 2 ^ a := by
  exact hu.exists_uniform_weight_power_bound.trans (one_le_pow₀ (by norm_num))

def exists_nonzero_generators_with_one (h : ℕ) : DifferentialHeightData := tripotent_period_estimate (Finsupp.single 0 (h : ℤ))

lemma generator_lie_support (h : ℕ) : LieSupportProjector 0 1 (exists_nonzero_generators_with_one h) := by
  refine monomial_support_in_interval fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma generator_norm_le {D : ℕ} (hD : 0 < D) (h : ℕ) : isi_100 D (exists_nonzero_generators_with_one h) ≤ 2 ^ (h / D + 1) := by
  have hl : sum_nat_abs_coeff_le (Finsupp.single 0 (h : ℤ)) = h := by simp [sum_nat_abs_coeff_le, Finsupp.sum_single_index]
  rw [exists_nonzero_generators_with_one, weighted_norm_monomial, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ Adj_101 O T normalization_eq tower_specialization_condition : Type} [Fintype Γ] [Fintype Adj_101] {B : ℕ} (e : Fin B → (Adj_101 ≃ O × T))
  {Ll : Γ → normalization_eq → Adj_101 → DifferentialHeightData} {Lr : Γ → tower_specialization_condition → Adj_101 → DifferentialHeightData} {ind_102 : Fin B → Γ × O × O → T → T → DifferentialHeightData}

lemma pullback_smul_left (w : DifferentialHeightData) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) :
    w * exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates = exists_branched_fibers_and_pullback e (fun γ x s => w * Ll γ x s) Lr ind_102 xl real_coordinates := by
  simp only [exists_branched_fibers_and_pullback, mul_sum, mul_assoc]

lemma lie_support_projector_pullback {i : ℕ} (e1 : ∀ γ x s, LieSupportProjector 0 i (Ll γ x s)) (e2 : ∀ γ x s, LieSupportProjector 0 i (Lr γ x s))
    (spe_100 : ∀ j z a b, LieSupportProjector 0 i (ind_102 j z a b)) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) : LieSupportProjector 0 i (exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates) := by
  exact LieSupportProjector.pol_100 fun γ _ => LieSupportProjector.pol_100 fun sg _ => (LieSupportProjector.mul (e1 _ _ _) (e2 _ _ _)).mul (LieSupportProjector.witt_filtration_finset_prod fun c _ => spe_100 _ _ _ _)

lemma pullback_height_bound {D m g : ℕ} (n1 : ∀ γ x s, isi_100 D (Ll γ x s) ≤ 2 ^ m) (power_growth_estimate_of_le_pow : ∀ γ x s, isi_100 D (Lr γ x s) ≤ 2 ^ m)
    (polynomial_bound_by_sixth_power : ∀ j z a b, isi_100 D (ind_102 j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card Adj_101 ≤ 2 ^ g) (xl : normalization_eq) (real_coordinates : tower_specialization_condition) :
    isi_100 D (exists_branched_fibers_and_pullback e Ll Lr ind_102 xl real_coordinates) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → Adj_101), isi_100 D (Ll γ xl (sg 0) * Lr γ real_coordinates (sg (.last B)) *
      ∏ c, ind_102 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (height_mul_le_pow_add (height_mul_le_pow_add (n1 _ _ _) (power_growth_estimate_of_le_pow _ _ _)) (product_bound_le_pow_card_mul fun c => polynomial_bound_by_sixth_power c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → Adj_101) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → Adj_101) = card Adj_101 ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := Adj_101)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (height_sum_le_pow hΓ fun γ => height_sum_le_pow hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {DifferentialGeneratingSystem : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma frame_kernel_comparison_comp {Φ Φ' : Z → T → T → DifferentialHeightData} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c Φ Φ') (r : Z' → Z) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.combine_projector_height_bounds (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928) fun _ _ _ => by simp
  exact (H'.generating_system_reindex (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma diagonal_indicator_congr {f f' : Z → DifferentialHeightData} (H : frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    frame_kernel_comparison DifferentialGeneratingSystem h i k c (fun z (a b : T) => f z * algebraic_independent_of_adjoin_eq_top (a = b)) fun z a b => f' z * algebraic_independent_of_adjoin_eq_top (a = b) := by
  have H' := H.combine_projector_height_bounds (m := 0) (T' := T) (A := Unit) (fun _ a b _ => algebraic_independent_of_adjoin_eq_top (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928) fun _ _ _ => by simpa using integral_bound_le_one _
  exact (H'.generating_system_reindex (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma rank_add_le_2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma adjoint_generation_mono (DifferentialGeneratingSystem : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : DifferentialGeneratingSystem.ρ h i ≤ DifferentialGeneratingSystem.ρ h j := by
  exact DifferentialGeneratingSystem.rho_monotone_right h hij

lemma square_corner_bounds_comp {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, congruent_at_prime (2 * k₀ / 2 ^ s) (algebraic_independent_of_adjoin_eq_top (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : SquareCornerBounds s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, congruent_at_prime (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : SquareCornerBounds s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, congruent_at_prime (2 * r / 2 ^ s) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast rank_add_le_2 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).leading_term_add_of_vanish (D₁ x y))).trans
      ((hc₂ x y).leading_term_add_of_vanish (D₁ x y))
    have c' := c.leading_term_add_of_vanish (-A₄ x y)
    rw [show algebraic_independent_of_adjoin_eq_top (x = y) / 2 + A₄ x y + -A₄ x y = algebraic_independent_of_adjoin_eq_top (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma prime_congruence_error_bound {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, congruent_at_prime (2 * r / 2 ^ s) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (local_exponent_sum_sub_correction : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, congruent_at_prime (1 / (16 * card X)) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := card_le_rank_mul_log_aux A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have shifted_commutator_sandwich_eq_zero : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA shifted_commutator_sandwich_eq_zero
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast local_exponent_sum_sub_correction
  push_cast at hg
  have mul_106 := shifted_commutator_sandwich_eq_zero.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at mul_106
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := mul_106
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
