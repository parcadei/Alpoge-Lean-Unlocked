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
  simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem homogenize_mul_2 (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp only [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, smul_mul_smul_comm, ← sum_product',
    sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, matrix_anticommutator_eq_zero, mem_antidiagonal, mem_product, and_self, and_true] at h ⊢
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, matrix_anticommutator_eq_zero, mem_antidiagonal, mem_product, and_true] at h ⊢
    rw [map_add, h.2.1, h.2.2, h.1]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    rw [← h.2]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, matrix_anticommutator_eq_zero, mem_product] at h
    rw [← h.2.1, ← h.2.2]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2, Finsupp.add_apply, pow_add, prod_mul_distrib]

theorem hom_one_coeff (τ : σ → K) (k : ℕ) : hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hom, hk]
  · refine sum_eq_zero fun I hI => ?_
    rw [MvPowerSeries.coeff_one, ite_eq_right, smul_zero]
    rintro rfl
    exact hk (matrix_anticommutator_eq_zero.1 hI).symm

def analytic_function_space (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem coeff_coordinate_series (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (analytic_function_space j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem hom_analytic_function_space_apply (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) : hom τ (analytic_function_space j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (matrix_anticommutator_eq_zero.2 (Finsupp.degree_single _ _)) fun I hI eva_108 => ?_]
  · rw [coeff_coordinate_series, Finsupp.single_eq_same, ite_eq_left rfl, prod_eq_single_of_mem j (mem_univ j) fun i _ hi => ?_,
      Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · rw [coeff_coordinate_series, ite_eq_right, smul_zero]
    intro h
    have hk := matrix_anticommutator_eq_zero.1 hI
    rw [h, Finsupp.degree_single] at hk
    exact eva_108 (hk ▸ h)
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

theorem graded_projection_mul_hom (h : GradedPowerSeriesAction G A f c) (τ : σ → K) (a : ℤ) (k : ℕ) : G.π a * hom τ c k = hom τ c k * G.π (a + k) := by
  rw [hom, mul_sum, sum_mul]
  exact sum_congr rfl fun I hI => by rw [mul_smul_comm, smul_mul_assoc, h.deg, matrix_anticommutator_eq_zero.1 hI]

theorem tendsto_of_flat_valuation_transfer : GradedPowerSeriesAction G A (1 : (σ → K) → M.toint_102.admissible_endomorphisms) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by
    rw [MvPowerSeries.coeff_one]
    split_ifs with hI
    · simp [hI]
    · simp
  up τ a b hab := by rw [Pi.one_apply, mul_one, G.ske_100 a b hab.ne']
  poly τ a k := by
    rw [Pi.one_apply, mul_one, hom_one_coeff]
    split_ifs with hk
    · simp [hk, G.idem]
    · rw [G.ske_100 a _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]

private theorem differential_elimination_bound (h : GradedPowerSeriesAction G A f c) (h' : GradedPowerSeriesAction G A g d) (τ : σ → K) {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : GradedPowerSeriesAction G A f c) (h' : GradedPowerSeriesAction G A g d) : GradedPowerSeriesAction G A (f * g) (c * d) where
  zero := by simp [MvPowerSeries.coeff_mul, -MvPowerSeries.coeff_zero_eq_constantCoeff, h.zero, h'.zero]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun J blo_104 => ?_
    rw [← mul_assoc, h.deg, mul_assoc, h'.deg, mul_assoc, ← mem_antidiagonal.1 blo_104, map_add, Nat.cast_add, add_assoc]
  up τ a b hab := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ)]
    exact product_eq_zero G fun e => differential_elimination_bound h h' τ (by omega)
  poly τ a k := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ), homogenize_mul_2, sum_mul,
      mul_eq_sum_support_product G ((antidiagonal k).image fun l => a + l.1) fun e he => differential_elimination_bound h h' τ ?_, sum_image ?_]
    · refine sum_congr rfl fun l hl => ?_
      have second := h'.poly τ (a + l.1) l.2
      have commute := h'.graded_projection_mul_hom τ (a + l.1) l.2
      rw [add_assoc, ← Nat.cast_add, mem_antidiagonal.1 hl] at second commute
      rw [h.poly, mul_assoc, ← mul_assoc (G.π _), second, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 (mem_coe.1 hl)
      have := mem_antidiagonal.1 (mem_coe.1 hl')
      simp only at e
      exact Prod.ext (by omega) (by omega)
    · by_contra lie_bracket_eq_zero_of_ne
      exact he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), mem_antidiagonal.2 (by simp only; omega),
        by simp only; omega⟩)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun J _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end GradedPowerSeriesAction

variable {G A}

theorem graded_action_list_prod (l : List ((σ → K) → M.toint_102.admissible_endomorphisms)) (h : ∀ f ∈ l, ∃ c, GradedPowerSeriesAction G A f c) :
    ∃ c, GradedPowerSeriesAction G A l.prod c :=
  List.prod_induction (fun f => ∃ c, GradedPowerSeriesAction G A f c) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩) ⟨1, GradedPowerSeriesAction.tendsto_of_flat_valuation_transfer⟩ h

theorem upper_triangular_diagonal_identity {u : M.toint_102.admissible_endomorphisms} {f : K → M.toint_102.admissible_endomorphisms}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, GradedPowerSeriesAction G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.exi_105 fun b => G.π (b - i) * u
  have deg : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.ext_of_mul_proj_eq fun b => by
    rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (a + i) b with rfl | hb
    · rw [G.idem (a + i), hU, add_sub_cancel_right, G.idem]
    · rw [G.ske_100 _ _ hb, G.ske_100 a _ (by omega), zero_mul, zero_mul, mul_zero]
  refine ⟨analytic_function_space j U, ?_, fun I a => ?_, fun τ a b hab => ?_, fun τ a k => ?_, fun τ => closed _ fun a b => ?_,
    fun I => ?_⟩
  · rw [coeff_coordinate_series, ite_eq_left (by simp)]
    exact G.ext_of_mul_proj_eq fun b => by rw [hU]; simp [diag]
  · rw [coeff_coordinate_series]
    split_ifs with hI
    · rw [deg]
      conv_rhs => rw [hI, Finsupp.degree_single, Finsupp.single_eq_same]
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, hom_analytic_function_space_apply, smul_mul_assoc, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf]
    exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [coeff_coordinate_series]
    split_ifs
    · refine closed _ fun a b => ?_
      rw [mul_assoc, hU]
      exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
    · exact A.zero_mem

theorem graded_conjugation_block {u : M.toint_102.admissible_endomorphisms} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K} (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.fif_100 (fun i => t⁻¹ ^ i) * u * G.fif_100 fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [projection_sandwich_eq_smul]
  rcases lt_or_ge b a with hb | hb
  · rw [up a b hb, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem graded_identity_block {u : M.toint_102.admissible_endomorphisms} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [mul_one, G.ske_100 a b hab.ne, zero_pow (by omega), zero_smul]
  · simp [diag, G.idem]
  · rw [mul_one, G.ske_100 a b hab.ne', up a b hab, smul_zero]

variable {G' : SquareSummableGrading M} (h : ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i) (φ : ℤ → K)
include h

theorem projection_mul_map_mul_projection_eq_zero {a b : ℤ} (hab : b < a) : G.π a * G'.fif_100 φ * G.π b = 0 := product_eq_zero G' fun e => by
  rw [mul_assoc (G.π a), G'.spectral_sum_mul_projection, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_ge e a with he | he
  · rw [projection_mul_eq_zero_of_lt_2 h he, zero_mul, smul_zero]
  · rw [mul_assoc, projection_mul_eq_zero_of_lt_2 (fun i => (h i).symm) (hab.trans_le he), mul_zero, smul_zero]

theorem projection_sum_projection (a : ℤ) : G.π a * G'.fif_100 φ * G.π a = φ a • G.π a := by
  rw [mul_eq_mul_projection_mul G' a fun e he => ?_, mul_assoc (G.π a), G'.spectral_sum_mul_projection, mul_smul_comm, smul_mul_assoc, projection_mul_projection_mul_self h]
  rw [mul_assoc (G.π a), G'.spectral_sum_mul_projection, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_gt_of_ne he with he | he
  · rw [projection_mul_eq_zero_of_lt_2 h he, zero_mul, smul_zero]
  · rw [mul_assoc, projection_mul_eq_zero_of_lt_2 (fun i => (h i).symm) he, mul_zero, smul_zero]

end Ari_102.Pri_101.FiniteSupportFamilies
