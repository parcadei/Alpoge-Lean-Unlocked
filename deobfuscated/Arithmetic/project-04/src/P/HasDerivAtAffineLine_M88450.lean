module
public import P.PeriodDerivationEqZero_M19136
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w_arith.AnalyticHypotheses

def matrix_coordinate_alg_hom (g : ℕ) : matrix_index_family_3 g →ₐ[ℂ] polynomial_index_space_1 g :=
  holomorphic_subalgebra.torus_approximation_of_linear_maps (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : polynomial_grid g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : polynomial_grid g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem coordinate_map_left_inverse (F : polynomial_index_space_1 g) : matrix_coordinate_alg_hom g (polynomial_algebra_map g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem map_theta_period_value (M : ℕ) (c : Der_100 g M) :
    matrix_coordinate_alg_hom g (theta_period_value M c) = theta_constant M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * theta_partial_derivative 0 M (matrix_of_coordinates fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * theta_partial_derivative 0 M (matrix_of_coordinates x.1) 0 c
  rw [one_smul]
  rfl

private def complex_matrix_coordinates (w : Fin g → ℂ) : period_matrix_index_type g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def grid_to_matrix_coordinates (y : polynomial_grid g → ℂ) : period_matrix_index_type g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem period_line_mem_domain {y : polynomial_grid g → ℂ} (hy : y ∈ complex_coordinate_domain g) (w : Fin g → ℂ) (t : ℂ) :
    grid_to_matrix_coordinates y + t • complex_matrix_coordinates w ∈ period_domain_open g := by
  have h : (fun s => (grid_to_matrix_coordinates y + t • complex_matrix_coordinates w) (.inl s)) = y := by
    funext s
    simp [grid_to_matrix_coordinates, complex_matrix_coordinates]
  show (fun s => (grid_to_matrix_coordinates y + t • complex_matrix_coordinates w) (.inl s)) ∈ complex_coordinate_domain g
  rw [h]
  exact hy

private theorem period_derivation_eq_sum (w : Fin g → ℂ) (G : matrix_index_family_3 g) :
    holomorphic_subalgebra.period_derivation (period_domain_open g) (complex_matrix_coordinates w) G =
      ∑ j, (2 * Real.pi * I * w j) • matrix_family_coordinate_derivation j G := by
  have wed_100 : complex_matrix_coordinates w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : period_matrix_index_type g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [complex_matrix_coordinates, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension G) x (complex_matrix_coordinates w) =
    holomorphic_subalgebra.value_1 x (∑ j, (2 * Real.pi * I * w j) • matrix_family_coordinate_derivation j G)
  rw [map_sum, wed_100, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : holomorphic_subalgebra.value_1 x (matrix_family_coordinate_derivation j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem has_deriv_at_affine_line (G : matrix_index_family_3 g) (x v : period_matrix_index_type g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ period_domain_open g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => holomorphic_subalgebra.exists_countable_compatible_extension G (x + s • v))
      (holomorphic_subalgebra.exists_countable_compatible_extension (holomorphic_subalgebra.period_derivation (period_domain_open g) v G) (x + t • v)) t := by
  rw [show holomorphic_subalgebra.exists_countable_compatible_extension _ (x + t • v) = _ from
    holomorphic_subalgebra.extend_apply_coe_1 (holomorphic_subalgebra.period_derivation (period_domain_open g) v G) ⟨x + t • v, hx t⟩,
    holomorphic_subalgebra.period_derivation_eq_coordinate]
  have hG : HasFDerivAt (holomorphic_subalgebra.exists_countable_compatible_extension G) (fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension G) (x + t • v)) (x + t • v) :=
    (holomorphic_subalgebra.differentiable_at_extension G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem iterated_period_derivation_translate (x v : period_matrix_index_type g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ period_domain_open g)
    (k : ℕ) (G : matrix_index_family_3 g) :
    iteratedDeriv k (fun s : ℂ => holomorphic_subalgebra.exists_countable_compatible_extension G (x + s • v)) =
      fun s => holomorphic_subalgebra.exists_countable_compatible_extension ((holomorphic_subalgebra.period_derivation (period_domain_open g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (holomorphic_subalgebra.period_derivation (period_domain_open g) v G)]
    congr 1
    funext t
    exact (has_deriv_at_affine_line G x v hx t).deriv

private theorem holomorphic_extension_vanishes_on_line (G : matrix_index_family_3 g) (x v : period_matrix_index_type g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ period_domain_open g)
    (h : ∀ k, holomorphic_subalgebra.exists_countable_compatible_extension ((holomorphic_subalgebra.period_derivation (period_domain_open g) v)^[k] G) x = 0) (t : ℂ) :
    holomorphic_subalgebra.exists_countable_compatible_extension G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => holomorphic_subalgebra.exists_countable_compatible_extension G (x + s • v)) :=
    fun s => (has_deriv_at_affine_line G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => holomorphic_subalgebra.exists_countable_compatible_extension G (x + s • v)) 0 = 0 := fun n => by
    rw [iterated_period_derivation_translate x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def iterated_coordinate_derivation (l : List (Fin g)) : matrix_index_family_3 g →ₗ[ℂ] matrix_index_family_3 g :=
  l.foldr (fun j L => (matrix_family_coordinate_derivation j).toLinearMap ∘ₗ L) LinearMap.id

private theorem iterated_coordinate_derivation_eq_foldr (l : List (Fin g)) (G : matrix_index_family_3 g) :
    iterated_coordinate_derivation l G = l.foldr (fun j G => matrix_family_coordinate_derivation j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => matrix_family_coordinate_derivation j G) ih

private theorem period_derivation_expansion {G : matrix_index_family_3 g}
    (h : ∀ l : List (Fin g), matrix_coordinate_alg_hom g (l.foldr (fun j G => matrix_family_coordinate_derivation j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    matrix_coordinate_alg_hom g (l.foldr (fun j G => matrix_family_coordinate_derivation j G)
      (holomorphic_subalgebra.period_derivation (period_domain_open g) (complex_matrix_coordinates w) G)) = 0 := by
  rw [← iterated_coordinate_derivation_eq_foldr, period_derivation_eq_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, iterated_coordinate_derivation_eq_foldr, smul_eq_zero]
  exact Or.inr hj

private theorem coordinate_period_derivations_commute {G : matrix_index_family_3 g}
    (h : ∀ l : List (Fin g), matrix_coordinate_alg_hom g (l.foldr (fun j G => matrix_family_coordinate_derivation j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), matrix_coordinate_alg_hom g (l.foldr (fun j G => matrix_family_coordinate_derivation j G)
      ((holomorphic_subalgebra.period_derivation (period_domain_open g) (complex_matrix_coordinates w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact period_derivation_expansion ih w

theorem map_iterated_coordinate_derivation {m : ℕ} {F : matrix_index_family_3 g}
    (hF : ∀ x x' : period_domain_open g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), matrix_coordinate_alg_hom g (l.foldr (fun j G => matrix_family_coordinate_derivation j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : period_domain_open g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x h_le_4022
    have hyo : (fun s => x.1 (.inl s)) ∈ complex_coordinate_domain g := x.2
    have hmem := period_line_mem_domain hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = grid_to_matrix_coordinates (fun s => x.1 (.inl s)) + (1 : ℂ) • complex_matrix_coordinates fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [grid_to_matrix_coordinates, complex_matrix_coordinates]
      · simp [grid_to_matrix_coordinates, complex_matrix_coordinates, h_le_4022]
      · simp [grid_to_matrix_coordinates, complex_matrix_coordinates]
    have h_loc_8439 : grid_to_matrix_coordinates (fun s => x.1 (.inl s)) ∈ period_domain_open g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := holomorphic_extension_vanishes_on_line F _ _ hmem (fun k => ?_) 1
    · rw [← hx, holomorphic_subalgebra.extend_apply_coe_1] at hz
      exact hz
    · have h0 := congrArg (fun G : polynomial_index_space_1 g => G.1 ⟨_, hyo⟩) (coordinate_period_derivations_commute h (fun j => x.1 (.inr (some j))) k [])
      exact (holomorphic_subalgebra.extend_apply_coe_1 _ ⟨_, h_loc_8439⟩).trans h0
  have hpos : ∀ x : period_domain_open g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ period_domain_open g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ complex_coordinate_domain g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : polynomial_algebra_map g (distinguished_polynomial_index g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have eva_108 : polynomial_algebra_map g (distinguished_polynomial_index g) ≠ 0 := by
    obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : period_matrix_index_type g → ℂ) ∈ period_domain_open g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : matrix_index_family_3 g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left eva_108

end w_arith.AbelianHeights_1
