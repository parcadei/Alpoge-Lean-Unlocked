module

public import P.MulEqSumSupportProduct_M92882

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.FiniteSupportFamilies
open Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.IntegerSetLimit
open Finset hiding antidiagonal mem_antidiagonal
open Finset.HasAntidiagonal
variable {K : Type} [Field K] {M : Fin_101.{0} K} {σ : Type} [Fintype σ] [DecidableEq σ]

section Hom
variable {E : Type} [Ring E] [Algebra K E]

def hom (τ : σ → K) (c : MvPowerSeries σ E) (k : ℕ) : E :=
  ∑ I ∈ finsuppAntidiag univ k, (∏ j, τ j ^ I j) • MvPowerSeries.coeff I c

theorem matrix_anticommutator_eq_zero {I : σ →₀ ℕ} {k : ℕ} : I ∈ finsuppAntidiag univ k ↔ I.degree = k := by
  simp [Finsupp.degree_eq_sum]

theorem homogenize_mul_2 (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp_rw [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨I, J, J'⟩ h <;>
    simp only [mem_sigma, mem_product, matrix_anticommutator_eq_zero, mem_antidiagonal, coe_sigma, Set.mem_sigma_iff,
      mem_coe] at h ⊢
  · exact ⟨by rw [← map_add, h.2, h.1], by simp⟩
  · exact ⟨by rw [map_add, h.2.1, h.2.2, h.1], by simp⟩
  · rw [h.2]
  · rw [h.2.1, h.2.2]
  · rw [← h.2, smul_mul_smul_comm]
    simp only [Finsupp.coe_add, Pi.add_apply, pow_add, prod_mul_distrib]

theorem hom_one_coeff (τ : σ → K) (k : ℕ) :
    hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  simp [hom, MvPowerSeries.coeff_one, matrix_anticommutator_eq_zero, eq_comm]

def analytic_function_space (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem coeff_coordinate_series (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (analytic_function_space j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem hom_analytic_function_space_apply (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) :
    hom τ (analytic_function_space j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (matrix_anticommutator_eq_zero.2 (Finsupp.degree_single _ _))]
  · simp [coeff_coordinate_series, Finsupp.single_apply, pow_ite]
  · intro I hI eva_108
    have hk := matrix_anticommutator_eq_zero.1 hI
    rw [coeff_coordinate_series, if_neg fun h' => eva_108 (h'.trans (by
      rw [h', Finsupp.degree_single] at hk; rw [hk])), smul_zero]
end Hom

variable (G : SquareSummableGrading M) (A : Subalgebra K M.toint_102.admissible_endomorphisms)

structure GradedPowerSeriesAction (f : (σ → K) → M.toint_102.admissible_endomorphisms) (c : MvPowerSeries σ M.toint_102.admissible_endomorphisms) : Prop where
  zero : MvPowerSeries.coeff 0 c = 1
  deg : ∀ I a, G.π a * MvPowerSeries.coeff I c = MvPowerSeries.coeff I c * G.π (a + I.degree)
  up : ∀ τ a b, b < a → G.π a * f τ * G.π b = 0
  poly : ∀ τ a (k : ℕ), G.π a * f τ * G.π (a + k) = hom τ c k * G.π (a + k)
  mem : ∀ τ, f τ ∈ A
  coeff_mem : ∀ I, MvPowerSeries.coeff I c ∈ A

namespace GradedPowerSeriesAction
variable {G A} {f g : (σ → K) → M.toint_102.admissible_endomorphisms} {c d : MvPowerSeries σ M.toint_102.admissible_endomorphisms}

theorem tendsto_of_flat_valuation_transfer : GradedPowerSeriesAction G A (1 : (σ → K) → M.toint_102.admissible_endomorphisms) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by rw [MvPowerSeries.coeff_one]; split_ifs with h <;> simp [h]
  up τ a b h := by rw [Pi.one_apply, mul_one, G.ske_100 _ _ h.ne']
  poly τ a k := by
    rw [hom_one_coeff, Pi.one_apply, mul_one]
    split_ifs with h
    · simp [h, G.idem]
    · rw [G.ske_100 _ _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by rw [MvPowerSeries.coeff_one]; split_ifs; exacts [A.one_mem, A.zero_mem]

private theorem differential_elimination_bound (h : GradedPowerSeriesAction G A f c) (h' : GradedPowerSeriesAction G A g d) (τ : σ → K) {a b e : ℤ}
    (he : e < a ∨ b < e) : G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : GradedPowerSeriesAction G A f c) (h' : GradedPowerSeriesAction G A g d) : GradedPowerSeriesAction G A (f * g) (c * d) where
  zero := by
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, sum_singleton, h.zero, h'.zero, one_mul]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, map_add, Nat.cast_add, ← add_assoc, ← mul_assoc, h.deg, mul_assoc,
      h'.deg, mul_assoc]
  up τ a b hb := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc]
    exact product_eq_zero G fun e => differential_elimination_bound h h' τ ((lt_or_ge e a).imp_right hb.trans_le)
  poly τ a k := by
    have hS : ∀ e ∉ (antidiagonal k).image fun l => a + (l.1 : ℤ), e < a ∨ a + k < e := by
      intro e he
      by_contra! hc
      refine he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), ?_, ?_⟩)
      · rw [mem_antidiagonal]; omega
      · dsimp only; omega
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc, mul_eq_sum_support_product G _ fun e he => differential_elimination_bound h h' τ (hS e he),
      sum_image ?_, homogenize_mul_2, sum_mul]
    · refine sum_congr rfl fun l hl => ?_
      rw [h.poly, ← mem_antidiagonal.1 hl, Nat.cast_add, ← add_assoc, mul_assoc,
        ← mul_assoc (G.π _), h'.poly, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 hl
      have := mem_antidiagonal.1 hl'
      dsimp only at e
      exact Prod.ext (by omega) (by omega)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end GradedPowerSeriesAction

variable {G A}

theorem graded_action_list_prod (l : List ((σ → K) → M.toint_102.admissible_endomorphisms)) (h : ∀ f ∈ l, ∃ c, GradedPowerSeriesAction G A f c) :
    ∃ c, GradedPowerSeriesAction G A l.prod c :=
  List.prod_induction _ (fun _ _ ⟨_, hc⟩ ⟨_, hd⟩ => ⟨_, hc.mul hd⟩) ⟨1, GradedPowerSeriesAction.tendsto_of_flat_valuation_transfer⟩ h

theorem upper_triangular_diagonal_identity {u : M.toint_102.admissible_endomorphisms} {f : K → M.toint_102.admissible_endomorphisms}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, GradedPowerSeriesAction G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.exi_105 fun b => G.π (b - i) * u
  have h_loc_10578 : U 0 = 1 := G.ext_of_mul_proj_eq fun b => by rw [hU, Nat.cast_zero, sub_zero, diag, one_mul]
  have h_loc_8693 : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.ext_of_mul_proj_eq fun b => by
    rw [mul_assoc, hU, mul_assoc (U i), G.graded_projection_mul, ← mul_assoc, ← mul_assoc, G.graded_projection_mul]
    split_ifs with h1 h2 h2 <;> first | omega | (rw [← h2, hU, add_sub_cancel_right]) | simp
  have hme_110 : ∀ i, U i ∈ A := fun i => closed _ fun a b => by
    rw [mul_assoc, hU]
    exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
  refine ⟨analytic_function_space j U, ⟨by simp [coeff_coordinate_series, h_loc_10578], fun I a => ?_, fun τ a b hab => ?_,
    fun τ a k => ?_, fun τ => ?_, fun I => ?_⟩⟩
  · rw [coeff_coordinate_series]
    split_ifs with hI
    · rw [h_loc_8693, hI]; simp
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, hom_analytic_function_space_apply, smul_mul_assoc, hU, add_sub_cancel_right, add_sub_cancel_left,
      Int.toNat_natCast]
  · exact closed _ fun a b => by
      rw [hf]
      exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [coeff_coordinate_series]
    split_ifs
    exacts [hme_110 _, A.zero_mem]

theorem graded_conjugation_block {u : M.toint_102.admissible_endomorphisms} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K}
    (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.fif_100 (fun i => t⁻¹ ^ i) * u * G.fif_100 fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [projection_sandwich_eq_smul]
  rcases lt_or_ge b a with hab | hab
  · rw [up a b hab, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (by omega), neg_add_eq_sub]

theorem graded_identity_block {u : M.toint_102.admissible_endomorphisms} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [mul_one]
  rcases lt_trichotomy b a with h | rfl | h
  · rw [G.ske_100 _ _ h.ne', up a b h, smul_zero]
  · rw [G.idem, sub_self, Int.toNat_zero, pow_zero, one_smul, diag]
  · rw [G.ske_100 _ _ h.ne, zero_pow (by omega), zero_smul]

variable {G' : SquareSummableGrading M} (h : ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i) (φ : ℤ → K)
include h

private theorem eval_sum_elim_eq_algebra_map_mul {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * G'.fif_100 φ * G'.π e * G.π b = 0 := by
  rw [mul_assoc (G.π a), G'.spectral_sum_mul_projection, mul_smul_comm, smul_mul_assoc]
  rcases he with he | he
  · rw [projection_mul_eq_zero_of_lt_2 h he, zero_mul, smul_zero]
  · rw [mul_assoc, projection_mul_eq_zero_of_lt_2 (fun i => (h i).symm) he, mul_zero, smul_zero]

theorem projection_mul_map_mul_projection_eq_zero {a b : ℤ} (hab : b < a) : G.π a * G'.fif_100 φ * G.π b = 0 :=
  product_eq_zero G' fun e => eval_sum_elim_eq_algebra_map_mul h φ ((lt_or_ge e a).imp_right hab.trans_le)

theorem projection_sum_projection (a : ℤ) : G.π a * G'.fif_100 φ * G.π a = φ a • G.π a := by
  rw [mul_eq_mul_projection_mul G' a fun d hd => eval_sum_elim_eq_algebra_map_mul h φ (lt_or_gt_of_ne hd), mul_assoc (G.π a), G'.spectral_sum_mul_projection,
    mul_smul_comm, smul_mul_assoc, projection_mul_projection_mul_self h]

end Ari_102.Pri_101.FiniteSupportFamilies
