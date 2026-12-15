module
public import P.EliminationOfContinuousPolynomials_M21670

noncomputable section

namespace w_arith.AbelianHeights_1

open Finset

variable {g : ℕ}

private def triangular_quadratic_form (T : upper_triangular_indices g → ℤ) (x : Fin g → ℝ) : ℝ :=
  ∑ p : upper_triangular_indices g, (T p : ℝ) * x p.1.1 * x p.1.2

private def diagonal_index (j : Fin g) : upper_triangular_indices g := ⟨(j, j), le_rfl⟩

private lemma admissible_fourier_diagonal_nonneg {T : upper_triangular_indices g → ℤ} (hT : admissible_fourier_index T) (j : Fin g) :
    0 ≤ T (diagonal_index j) := by
  have h : 0 ≤ triangular_quadratic_form T (Pi.single j 1) := hT _
  unfold triangular_quadratic_form at h
  rw [Finset.sum_eq_single (diagonal_index j)] at h
  · simpa [diagonal_index] using h
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

private lemma quadratic_form_eval_pair (T : upper_triangular_indices g → ℤ) (p : upper_triangular_indices g) (hp : p.1.1 < p.1.2)
    (s : ℝ) : triangular_quadratic_form T (Pi.single p.1.1 1 + Pi.single p.1.2 s) =
      T (diagonal_index p.1.1) + T (diagonal_index p.1.2) * s ^ 2 + T p * s := by
  classical
  have eva_108 : p.1.1 ≠ p.1.2 := hp.ne
  have h12 : diagonal_index p.1.1 ≠ diagonal_index p.1.2 := by
    intro h; exact eva_108 (congrArg (fun q : upper_triangular_indices g => q.1.1) h)
  have h_ne_197 : diagonal_index p.1.1 ≠ p := by
    intro h; exact eva_108 (congrArg (fun q : upper_triangular_indices g => q.1.2) h)
  have h2p : diagonal_index p.1.2 ≠ p := by
    intro h; exact eva_108 (congrArg (fun q : upper_triangular_indices g => q.1.1) h).symm
  unfold triangular_quadratic_form
  rw [← Finset.sum_subset (Finset.subset_univ {diagonal_index p.1.1, diagonal_index p.1.2, p})]
  · rw [Finset.sum_insert (by simp [h12, h_ne_197]), Finset.sum_insert (by simp [h2p]),
      Finset.sum_singleton]
    simp [diagonal_index, eva_108, eva_108.symm]
    ring
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := hq
    have key : (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.1 = 0 ∨
        (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.2 = 0 := by
      by_cases a1 : q.1.1 = p.1.1
      · by_cases evr_100 : q.1.2 = p.1.1
        · exact absurd (Subtype.ext (Prod.ext a1 evr_100 : q.1 = (diagonal_index p.1.1).1)) tangent_size_one_of_height_axioms
        · by_cases blm_100 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a1 blm_100 : q.1 = p.1)) hq3
          · right; simp [evr_100, blm_100]
      · by_cases a2 : q.1.1 = p.1.2
        · by_cases blm_100 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a2 blm_100 : q.1 = (diagonal_index p.1.2).1)) rat_norm_inv_two_le_one
          · by_cases evr_100 : q.1.2 = p.1.1
            · exfalso
              have := q.2
              rw [a2, evr_100] at this
              exact absurd this (not_le.mpr hp)
            · right; simp [evr_100, blm_100]
        · left; simp [a1, a2]
    rcases key with h | h <;> simp [h]

private lemma off_diagonal_le_diagonal_sum {T : upper_triangular_indices g → ℤ}
    (hT : admissible_fourier_index T) (p : upper_triangular_indices g) (hp : p.1.1 < p.1.2) :
    |T p| ≤ T (diagonal_index p.1.1) + T (diagonal_index p.1.2) := by
  have h1 : 0 ≤ triangular_quadratic_form T (Pi.single p.1.1 1 + Pi.single p.1.2 1) := hT _
  have h2 : 0 ≤ triangular_quadratic_form T (Pi.single p.1.1 1 + Pi.single p.1.2 (-1)) := hT _
  rw [quadratic_form_eval_pair T p hp] at h1 h2
  have h_loc_21736 : (0 : ℝ) ≤ T (diagonal_index p.1.1) + T (diagonal_index p.1.2) + T p := by nlinarith
  have h2' : (0 : ℝ) ≤ T (diagonal_index p.1.1) + T (diagonal_index p.1.2) - T p := by nlinarith
  have ist_101 : 0 ≤ T (diagonal_index p.1.1) + T (diagonal_index p.1.2) + T p := by exact_mod_cast h_loc_21736
  have ite_101 : 0 ≤ T (diagonal_index p.1.1) + T (diagonal_index p.1.2) - T p := by exact_mod_cast h2'
  rw [abs_le]
  constructor <;> linarith

private lemma abs_entry_le_triangular_bound {T : upper_triangular_indices g → ℤ} (hT : admissible_fourier_index T) (p : upper_triangular_indices g) :
    |T p| ≤ triangular_index_weight T := by
  classical
  have hnn := admissible_fourier_diagonal_nonneg hT
  have trace_bound_of_entry_bounds : triangular_index_weight T = ∑ j, T (diagonal_index j) := rfl
  rw [trace_bound_of_entry_bounds]
  rcases lt_or_eq_of_le p.2 with hp | hp
  · have eva_108 : p.1.1 ≠ p.1.2 := hp.ne
    calc |T p| ≤ T (diagonal_index p.1.1) + T (diagonal_index p.1.2) := off_diagonal_le_diagonal_sum hT p hp
      _ = ∑ j ∈ {p.1.1, p.1.2}, T (diagonal_index j) := by rw [Finset.sum_pair eva_108]
      _ ≤ ∑ j, T (diagonal_index j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  · have hpd : p = diagonal_index p.1.1 := Subtype.ext (Prod.ext rfl hp.symm)
    rw [hpd, abs_of_nonneg (hnn _)]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)

private lemma mem_box_of_weight_gap {T : upper_triangular_indices g → ℤ} (hT : admissible_fourier_index T) {X : ℤ}
    (hX : triangular_index_weight T ≤ X) :
    T ∈ Fintype.piFinset fun _ : upper_triangular_indices g => Finset.Icc (-X) X := by
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_Icc]
  exact abs_le.mp ((abs_entry_le_triangular_bound hT p).trans hX)

private lemma card_upper_triangular_indices_3 (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range n, (n + 1 - i) = ∑ i ∈ Finset.range n, ((n - i) + 1) :=
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        show n + 1 - n = 1 by omega]
      nlinarith [ih]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  simp only [Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun i => g - i)]
  have := hsum g
  omega

public theorem continuous_polynomial_condition_holds : card_admissible_fourier_indices_bound := by
  intro g
  refine ⟨2, fun X hX => ⟨Fintype.piFinset fun _ : upper_triangular_indices g => Finset.Icc (-⌊X⌋) ⌊X⌋,
    fun T hT h_le_169 => mem_box_of_weight_gap hT (Int.le_floor.mpr h_le_169), ?_⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_upper_triangular_indices_3, Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have h1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) ≤ 2 * X + 1 := by
    rw [show ⌊X⌋ + 1 - -⌊X⌋ = 2 * ⌊X⌋ + 1 by ring]
    have : ((2 * ⌊X⌋ + 1).toNat : ℤ) = 2 * ⌊X⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((2 * ⌊X⌋ + 1).toNat : ℝ) = ((2 * ⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]
    push_cast
    linarith [Int.floor_le X]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h1 _

end w_arith.AbelianHeights_1
