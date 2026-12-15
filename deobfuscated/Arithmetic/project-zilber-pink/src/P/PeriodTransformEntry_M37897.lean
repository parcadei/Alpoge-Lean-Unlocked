module
public import P.SymmetricMatrixOfUpperEntries_M99317
public import P.PeriodTransformMatrixMemSymplecticGrou_M61820
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem det_eq_prod_diag_of_block_order {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → Fin 4) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  have hM : M.BlockTriangular b := fun i j hij =>
    h i j (fun e => by subst e; exact lt_irrefl _ hij) hij.le
  have hd : ∀ k, M.toSquareBlock b k = diagonal fun i : {a // b a = k} => M i i := by
    intro k
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [toSquareBlock_def]
    · rw [diagonal_apply_ne _ hij, toSquareBlock_def, of_apply]
      exact h _ _ (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])
  rw [hM.det_fintype]
  simp_rw [hd, det_diagonal]
  exact Fintype.prod_fiberwise b fun i => M i i

private theorem matrix_of_coordinates_add_single_some (x : polynomial_grid g → ℂ) (t : ℂ) (p : upper_triangular_indices g) :
    matrix_of_coordinates (x + t • Pi.single (some p) 1) = matrix_of_coordinates x + t • upper_triangular_basis_matrix p := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem matrix_of_coordinates_add_single_none (x : polynomial_grid g → ℂ) (t : ℂ) :
    matrix_of_coordinates (x + t • Pi.single none 1) = matrix_of_coordinates x := by
  simp [matrix_of_coordinates]

private theorem symmetric_matrix_entry (p : upper_triangular_indices g) (a c : Fin g) :
    upper_triangular_basis_matrix p a c =
      (if p.1.1 = a ∧ p.1.2 = c then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = c then 1 else 0) := by
  simp [upper_triangular_basis_matrix, Matrix.single_apply]

private theorem upper_basis_update_apply_of_ne (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (p : upper_triangular_indices g) {a c : Fin g} (h : ¬(p.1.1 = a ∧ p.1.2 = c)) (h' : ¬(p.1.2 = a ∧ p.1.1 = c)) :
    (τ + t • upper_triangular_basis_matrix p) a c = τ a c := by
  simp [symmetric_matrix_entry, h, h']

private theorem period_transform_entry (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (p : upper_triangular_indices (g + 1)) :
    upper_triangular_entries (period_matrix_first_pivot_transform τ) p =
      if p.1.1 = 0 then (if p.1.2 = 0 then -1 / τ 0 0 / 2 else τ 0 p.1.2 / τ 0 0)
      else if p.1.1 = p.1.2 then (τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0) / 2
      else τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i ≤ j := hij
  simp only [upper_triangular_entries, period_matrix_first_pivot_transform, of_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
    by_cases e : i = j
    · subst e
      simp [hi]
    · simp [hi, hj, e]

private theorem upper_triangular_entry_congr {σ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (p : upper_triangular_indices (g + 1)) (h_loc_19828 : σ 0 0 = τ 0 0) (hlo_156 : σ p.1.1 0 = τ p.1.1 0)
    (hei_103 : σ 0 p.1.2 = τ 0 p.1.2) (h_loc_5274 : σ p.1.1 p.1.2 = τ p.1.1 p.1.2) :
    upper_triangular_entries (period_matrix_first_pivot_transform σ) p = upper_triangular_entries (period_matrix_first_pivot_transform τ) p := by
  rw [period_transform_entry, period_transform_entry, h_loc_19828, hlo_156, hei_103, h_loc_5274]

private theorem siegel_first_entry_ne_zero_1 {y : polynomial_grid (g + 1) → ℂ} (hy : Siegel_1 (matrix_of_coordinates y)) :
    matrix_of_coordinates y 0 0 ≠ 0 := by
  intro h
  have := hy.2.diag_pos (i := 0)
  simp [h] at this

private theorem neg_i_mul_entry_mem_slit_plane {y : polynomial_grid (g + 1) → ℂ} (hy : Siegel_1 (matrix_of_coordinates y)) :
    -I * matrix_of_coordinates y 0 0 ∈ slitPlane := by
  have := hy.2.diag_pos (i := 0)
  rw [mem_slitPlane_iff]
  left
  simpa using this

private theorem cont_diff_matrix_entry (i j : Fin g) :
    ContDiff ℂ ∞ (fun y : polynomial_grid g → ℂ => matrix_of_coordinates y i j) := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem cont_diff_on_weighted_matrix_action :
    ContDiffOn ℂ ∞ (weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value) (complex_coordinate_domain (g + 1)) := by
  have hE : ∀ i j : Fin (g + 1), ContDiffOn ℂ ∞ (fun y : polynomial_grid (g + 1) → ℂ => matrix_of_coordinates y i j)
      (complex_coordinate_domain (g + 1)) := fun i j => (cont_diff_matrix_entry i j).contDiffOn
  have h0 : ∀ y ∈ (complex_coordinate_domain (g + 1) : Set (polynomial_grid (g + 1) → ℂ)), matrix_of_coordinates y 0 0 ≠ 0 :=
    fun y hy => siegel_first_entry_ne_zero_1 hy
  refine contDiffOn_pi.2 fun o => ?_
  cases o with
  | none =>
    have hc : ContDiffOn ℂ ∞ (fun u : ℂ => u ^ (-(1 / 2 : ℂ))) slitPlane :=
      (DifferentiableOn.cpow_const differentiableOn_id fun u hu => hu).contDiffOn isOpen_slitPlane
    have hf := hc.comp ((contDiffOn_const (c := -I)).mul (hE 0 0)) fun y hy => neg_i_mul_entry_mem_slit_plane hy
    exact (contDiff_apply ℂ ℂ (none : polynomial_grid (g + 1))).contDiffOn.mul hf
  | some p =>
    simp only [weighted_matrix_action, Option.elim_some, period_transform_entry]
    split_ifs
    · exact (contDiffOn_const.div (hE 0 0) h0).div_const 2
    · exact (hE 0 _).div (hE 0 0) h0
    · exact ((hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)).div_const 2
    · exact (hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)


private def grid_point_label : polynomial_grid (g + 1) → Fin 4
  | none => 2
  | some p => if p.1.1 = 0 then (if p.1.2 = 0 then 3 else 1) else 0

private def upper_triangular_index (p : upper_triangular_indices (g + 1)) : ℕ :=
  if p.1.1 = 0 then (if p.1.2 = 0 then 2 else 1) else 0

private theorem sum_triangular_weights : ∑ p : upper_triangular_indices (g + 1), upper_triangular_index p = g + 2 := by
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2)
    (p := fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2) (by simp)
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0)
  rw [show ∑ p : upper_triangular_indices (g + 1), upper_triangular_index p = ∑ p : upper_triangular_indices (g + 1),
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0) p.1 from rfl,
    ← h, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  omega

private theorem fderiv_single_eq_deriv {F : (polynomial_grid (g + 1) → ℂ) → polynomial_grid (g + 1) → ℂ}
    {x : polynomial_grid (g + 1) → ℂ} (hF : DifferentiableAt ℂ F x) (q o : polynomial_grid (g + 1)) :
    fderiv ℂ F x (Pi.single q 1) o = deriv (fun t : ℂ => F (x + t • Pi.single q 1) o) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • (Pi.single q 1 : polynomial_grid (g + 1) → ℂ)) (Pi.single q 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single q 1 : polynomial_grid (g + 1) → ℂ)).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact ((hasDerivAt_pi.1 h) o).deriv.symm

theorem det_fderiv_weighted_action (x : complex_coordinate_domain (g + 1)) :
    LinearMap.det (fderiv ℂ (weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value) x.1 :
        (polynomial_grid (g + 1) → ℂ) →ₗ[ℂ] polynomial_grid (g + 1) → ℂ) =
      (-I) ^ (g + 2) * period_matrix_value (matrix_of_coordinates x.1) ^ (2 * (g + 1) + 3) := by
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  have hF : DifferentiableAt ℂ (weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value) x.1 :=
    (cont_diff_on_weighted_matrix_action.contDiffAt ((complex_coordinate_domain (g + 1)).isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have h0 : matrix_of_coordinates x.1 0 0 ≠ 0 := siegel_first_entry_ne_zero_1 hx
  have hnone : ∀ t : ℂ, weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value (x.1 + t • Pi.single none 1) none =
      (x.1 none + t) * period_matrix_value (matrix_of_coordinates x.1) := by
    intro t
    simp [weighted_matrix_action, matrix_of_coordinates_add_single_none]
  have hsome : ∀ (t : ℂ) (p q : upper_triangular_indices (g + 1)),
      weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value (x.1 + t • Pi.single (some q) 1) (some p) =
        upper_triangular_entries (period_matrix_first_pivot_transform (matrix_of_coordinates x.1 + t • upper_triangular_basis_matrix q)) p := by
    intro t p q
    simp [weighted_matrix_action, matrix_of_coordinates_add_single_some]
  rw [← LinearMap.det_toMatrix']
  rw [det_eq_prod_diag_of_block_order _ grid_point_label ?_]
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_single_eq_deriv hF]
    rw [Fintype.prod_option]
    have hκ : deriv (fun t : ℂ => weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value
        (x.1 + t • Pi.single none 1) none) 0 = period_matrix_value (matrix_of_coordinates x.1) := by
      simp only [hnone]
      have h := (hasDerivAt_id' (0 : ℂ)).const_add (x.1 none) |>.mul_const (period_matrix_value (matrix_of_coordinates x.1))
      exact h.deriv.trans (one_mul _)
    have hp : ∀ p : upper_triangular_indices (g + 1), deriv (fun t : ℂ => weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform
        period_matrix_value (x.1 + t • Pi.single (some p) 1) (some p)) 0 =
          (matrix_of_coordinates x.1 0 0)⁻¹ ^ upper_triangular_index p := by
      intro p
      simp only [hsome]
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hij' : i ≤ j := hij
      simp only [upper_triangular_index]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte]
          have h1 : HasDerivAt (fun t : ℂ => matrix_of_coordinates x.1 0 0 + 2 * t) 2 0 := by
            simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrix_of_coordinates x.1 0 0)
          have h2 := (h1.inv (by simpa using h0)).neg.div_const 2
          have h3 : HasDerivAt (fun t : ℂ => -(matrix_of_coordinates x.1 0 0 + 2 * t)⁻¹ / 2)
              ((matrix_of_coordinates x.1 0 0)⁻¹ ^ 2) 0 := by
            convert h2 using 1
            rw [mul_zero, add_zero, inv_pow]
            field_simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [period_transform_entry, symmetric_matrix_entry]
          ring
        · simp only [hj, ↓reduceIte]
          have h3 : HasDerivAt (fun t : ℂ => (matrix_of_coordinates x.1 0 j + t) / matrix_of_coordinates x.1 0 0)
              ((matrix_of_coordinates x.1 0 0)⁻¹ ^ 1) 0 := by
            convert ((hasDerivAt_id' (0 : ℂ)).const_add (matrix_of_coordinates x.1 0 j)).div_const (matrix_of_coordinates x.1 0 0) using 1
            simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [period_transform_entry, symmetric_matrix_entry, hj, Ne.symm hj]
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
        simp only [hi, ↓reduceIte, pow_zero]
        by_cases e : i = j
        · subst e
          have h3 : HasDerivAt (fun t : ℂ =>
              (matrix_of_coordinates x.1 i i + 2 * t - matrix_of_coordinates x.1 i 0 * matrix_of_coordinates x.1 0 i / matrix_of_coordinates x.1 0 0) / 2)
              1 0 := by
            convert ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrix_of_coordinates x.1 i i)).sub_const
              (matrix_of_coordinates x.1 i 0 * matrix_of_coordinates x.1 0 i / matrix_of_coordinates x.1 0 0)).div_const 2 using 1
            ring
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [period_transform_entry, symmetric_matrix_entry, hi]
          ring
        · have h3 : HasDerivAt (fun t : ℂ =>
              matrix_of_coordinates x.1 i j + t - matrix_of_coordinates x.1 i 0 * matrix_of_coordinates x.1 0 j / matrix_of_coordinates x.1 0 0) 1 0 :=
            ((hasDerivAt_id' (0 : ℂ)).const_add (matrix_of_coordinates x.1 i j)).sub_const _
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [period_transform_entry, symmetric_matrix_entry, hi, hj, e, Ne.symm e]
    rw [hκ, Finset.prod_congr rfl fun p _ => hp p, Finset.prod_pow_eq_pow_sum, sum_triangular_weights]
    have hf2 : period_matrix_value (matrix_of_coordinates x.1) ^ 2 = (-I * matrix_of_coordinates x.1 0 0)⁻¹ := by
      rw [period_matrix_value, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by push_cast; ring,
        cpow_neg_one]
    rw [show period_matrix_value (matrix_of_coordinates x.1) ^ (2 * (g + 1) + 3) =
      period_matrix_value (matrix_of_coordinates x.1) * (period_matrix_value (matrix_of_coordinates x.1) ^ 2) ^ (g + 2) by ring, hf2, mul_inv,
      mul_pow]
    have hI : (-I) ^ (g + 2) * (-I)⁻¹ ^ (g + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.2 I_ne_zero), one_pow]
    linear_combination (-(period_matrix_value (matrix_of_coordinates x.1) * (matrix_of_coordinates x.1 0 0)⁻¹ ^ (g + 2))) * hI
  · intro o q h_le_234 hb
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_single_eq_deriv hF]
    suffices h : (fun t : ℂ => weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value
        (x.1 + t • Pi.single q 1) o) = fun _ => weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value x.1 o by
      rw [h, deriv_const]
    funext t
    cases q with
    | none =>
      cases o with
      | none => exact absurd rfl h_le_234
      | some p => simp [weighted_matrix_action, matrix_of_coordinates_add_single_none]
    | some q =>
      obtain ⟨⟨a, c⟩, hac⟩ := q
      have h_le_8098 : a ≤ c := hac
      cases o with
      | none =>
        simp only [grid_point_label] at hb
        have hq : ¬(a = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl⟩
          simp at hb
        have h_loc_19828 : (matrix_of_coordinates x.1 + t • upper_triangular_basis_matrix ⟨(a, c), hac⟩) 0 0 = matrix_of_coordinates x.1 0 0 :=
          upper_basis_update_apply_of_ne _ _ _ hq fun h => hq ⟨h.2, h.1⟩
        simp [weighted_matrix_action, matrix_of_coordinates_add_single_some, period_matrix_value, h_loc_19828]
      | some p =>
        obtain ⟨⟨i, j⟩, hij⟩ := p
        have hij' : i ≤ j := hij
        have eva_108 : ¬(a = i ∧ c = j) := by
          rintro ⟨rfl, rfl⟩
          exact h_le_234 rfl
        simp only [grid_point_label] at hb
        rw [hsome, show weighted_matrix_action (g := g + 1) period_matrix_first_pivot_transform period_matrix_value x.1 (some ⟨(i, j), hij⟩) =
          upper_triangular_entries (period_matrix_first_pivot_transform (matrix_of_coordinates x.1)) ⟨(i, j), hij⟩ from rfl]
        apply upper_triangular_entry_congr <;>
          apply upper_basis_update_apply_of_ne <;>
          simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero] at hb eva_108 h_le_8098 hij' ⊢ <;>
          split_ifs at hb <;> omega

end w_arith.AbelianHeights_1
