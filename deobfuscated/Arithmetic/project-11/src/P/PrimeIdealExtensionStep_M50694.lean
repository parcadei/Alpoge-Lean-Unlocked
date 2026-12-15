import P.LocalComponentLifting_M78262
import P.TransferNonneg_M51599
import P.TranscendentalSecondCoordinate_M31256

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Finset

namespace residue_set_bound

variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

theorem transform_norm_triangle_bound [Infinite K] (D D' : weighted_atlas_transform.Data_1 M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) ≤ isi_100 (D.z b) + isi_100 (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : weighted_atlas_transform.Data_1 M (j + 1) → weighted_atlas_transform.Data_1 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using AverageEstimates.bounded_integral_filtration_zero
               · simpa [Function.update_of_ne h] using E.int a }
  let com_108 : weighted_atlas_transform.Data_1 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      exists_uniform_weight_relation := fun v w h => D.exists_uniform_weight_relation (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have mab_100 : ∀ E : weighted_atlas_transform.Data_1 M (j + 1), dist (E.exi_107.exi_113 p) ((drop E).exi_107.exi_113 p) ≤ isi_100 (E.z b) := fun E => by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, isi_100]
  have left : ∀ E : weighted_atlas_transform.Data_1 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).exi_107.exi_113 p = com_108.exi_107.exi_113 p := fun E hE hle_121 => by
    have := weighted_atlas_transform.data_reindex_shift com_108 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, com_108, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, com_108, hle_121 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := mab_100 D
  have n₂ := mab_100 D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) (com_108.exi_107.exi_113 p)]


def prime_ideal_extension_step {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem fin_three_cast_injective_1 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (prime_ideal_extension_step σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem derivation_mem_of_generators {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ prime_ideal_extension_step σ a ∧ prime_ideal_extension_step σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem extension_index_update_self {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    prime_ideal_extension_step (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [prime_ideal_extension_step]

theorem extension_step_update_ne {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    prime_ideal_extension_step (Function.update σ b i) a = prime_ideal_extension_step σ a := by
  simp [prime_ideal_extension_step, Function.update_of_ne h]

variable [CharZero K]

def tra_117 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, weighted_atlas_transform.is_bounded_integral_filtration (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    weighted_atlas_transform.Data_1 M k where
  g a := cast_int_matrix K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  exists_uniform_weight_relation a b h := by simpa [cast_int_matrix] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem transform_bilinear_bound (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, weighted_atlas_transform.is_bounded_integral_filtration (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (tra_117 z hz x hx).exi_107.polynomial_measure_constant (tra_117 z hz x hx).exi_107 ≤
      ∑ a, matrix_family_bilinear_form (z (x a)) ((tra_117 z hz x hx).exi_107.exi_113 ((x a : K), 1)) := by
  rw [← weighted_atlas_transform.Data_1.measure_constant_eq, weighted_atlas_transform.Data_1.PolynomialGrowthFiltration]
  have dg := AverageEstimates.fixed_pair_coefficient_bound_nonneg (tra_117 z hz x hx).exi_107
  have theta_addition_condition_of_plane_curve : ∀ a, (tra_117 z hz x hx).exi_107.matrix_action_weight ((tra_117 z hz x hx).g a) ((tra_117 z hz x hx).z a)
      ((tra_117 z hz x hx).R a) ≤ matrix_family_bilinear_form (z (x a)) ((tra_117 z hz x hx).exi_107.exi_113 ((x a : K), 1)) := fun a => by
    have := (weighted_atlas_transform.matrix_action_weight_le ((tra_117 z hz x hx).det a) (tra_117 z hz x hx).exi_107 _ _
      ((tra_117 z hz x hx).int a)).2
    have e : (-(tra_117 z hz x hx).g a 0 1, (tra_117 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [tra_117, cast_int_matrix]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => theta_addition_condition_of_plane_curve a]

theorem inverse_square_error_bound {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end residue_set_bound

open residue_set_bound in
theorem residue_set_estimate : residue_set_bound := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → weighted_atlas_transform.Data_1 M k := fun σ => tra_117 z hz (prime_ideal_extension_step σ) (fin_three_cast_injective_1 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).exi_107.exi_113 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).exi_107.polynomial_measure_constant (D σ).exi_107
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => matrix_family_bilinear_form (z (prime_ideal_extension_step σ b)) (h σ (prime_ideal_extension_step σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    matrix_family_bilinear_form (z (prime_ideal_extension_step (Function.update σ b i) b)) (h σ (prime_ideal_extension_step (Function.update σ b i) b))
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => transform_bilinear_bound z hz (prime_ideal_extension_step σ) (fin_three_cast_injective_1 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (pairing_sub_le_dist_mul_norm _ _ _).trans ?_
    have mab_100 : dist (h (Function.update σ b i) (prime_ideal_extension_step (Function.update σ b i) b))
        (h σ (prime_ideal_extension_step (Function.update σ b i) b)) ≤ r + r :=
      (transform_norm_triangle_bound (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, tra_117, extension_step_update_ne σ ha])
        (fun a ha => by simp [D, tra_117, extension_step_update_ne σ ha]) (AverageEstimates.one_point_factor_ne_zero (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => matrix_family_bilinear_form (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, extension_index_update_self]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => AverageEstimates.expect_update_eq_expect_1 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨prime_ideal_extension_step σ, D σ, derivation_mem_of_generators σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, isi_100 (h σ x) ^ 2 = G σ := fun x => ((D σ).exi_107.invariant_eq_square (AverageEstimates.one_point_factor_ne_zero _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hr, mul_pow, norm]
    push_cast
    ring
  have zero : isi_100 ((k : ℝ≥0)⁻¹ • (D σ).exi_107.exi_113 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [gauss_valuation_smul, mul_pow, ← (D σ).exi_107.invariant_eq_square (AverageEstimates.one_point_factor_ne_zero _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact inverse_square_error_bound (by exact_mod_cast hk) hσ

end w_arith.E.PrimePowerResidues
