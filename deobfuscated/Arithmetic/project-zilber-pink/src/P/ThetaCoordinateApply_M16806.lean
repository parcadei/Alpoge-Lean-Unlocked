module
public import P.SiegelCoordinatesNonempty_M89508
public import P.Value_M06289

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w_arith.AnalyticHypotheses TopologicalSpace

abbrev polynomial_grid (g : ℕ) := Option (upper_triangular_indices g)

def matrix_of_coordinates (x : polynomial_grid g → ℂ) : Matrix (Fin g) (Fin g) ℂ := symmetric_matrix_of_upper fun p => x (some p)

def complex_coordinate_domain (g : ℕ) : Opens (polynomial_grid g → ℂ) :=
  ⟨{x | Siegel_1 (matrix_of_coordinates x)},
    is_open_siegel_coordinates.preimage (f := fun (x : polynomial_grid g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev polynomial_index_space_1 (g : ℕ) := holomorphic_subalgebra (complex_coordinate_domain g)

instance : IsDomain (polynomial_index_space_1 g) := by
  refine holomorphic_subalgebra.holomorphic_subalgebra_is_domain (fun x hx y hy a b ha hb hab => convex_siegel_domain_1 hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem exists_siegel_lift_with_value {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (κ : ℂ) :
    ∃ x : complex_coordinate_domain g, matrix_of_coordinates x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := exists_upper_coordinates_of_symmetric hτ.1
  have hx : Siegel_1 (matrix_of_coordinates fun o => o.elim κ t) := by
    change Siegel_1 (symmetric_matrix_of_upper t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem analytic_theta_derivative (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) :
    ContDiffOn ℂ ∞ (fun x : polynomial_grid g → ℂ => theta_partial_derivative s M (matrix_of_coordinates x) 0 c) (complex_coordinate_domain g) := by
  have hf : ContDiff ℂ ∞ (fun x : polynomial_grid g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : polynomial_grid g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (complex_coordinate_domain g)
      {x | Siegel_1 (symmetric_matrix_of_upper x.1)} := fun x hx => hx
  have h := (theta_term_regular_on_siegel_domain s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, theta_partial_derivative, matrix_of_coordinates]

def distinguished_polynomial_index (g : ℕ) : polynomial_index_space_1 g := holomorphic_subalgebra.of_cont_diff_on (fun x => x none) (by fun_prop)

def polynomial_index_of_multiset (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) : polynomial_index_space_1 g :=
  holomorphic_subalgebra.of_cont_diff_on _ (analytic_theta_derivative s M c)

def theta_constant (M : ℕ) (c : Der_100 g M) : polynomial_index_space_1 g := distinguished_polynomial_index g * polynomial_index_of_multiset 0 M c

def theta_matrix_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → Der_100 g M) : ℂ :=
  (Matrix.of fun i j => theta_partial_derivative {j} M τ 0 (E i)).det

def rank_index_polynomial (M : ℕ) (E : Fin g → Der_100 g M) : polynomial_index_space_1 g :=
  distinguished_polynomial_index g ^ (g + 2) * (Matrix.of fun i j => polynomial_index_of_multiset {j} M (E i)).det

def combine_polynomial_indices (F : polynomial_grid g → polynomial_index_space_1 g) : polynomial_index_space_1 g :=
  ((2 * Real.pi * I) ^ Fintype.card (upper_triangular_indices g))⁻¹ • (distinguished_polynomial_index g ^ (2 * g + 3) * holomorphic_subalgebra.complement_jacobian F)

def frame_index (M : ℕ) (f : Frame g M) : polynomial_index_space_1 g := combine_polynomial_indices fun s => theta_constant M (f s)

def period_degree_condition (d : ℕ) (F : polynomial_index_space_1 g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : complex_coordinate_domain g, F.1 x = x.1 none ^ d * f (matrix_of_coordinates x.1)

private theorem det_apply_eq_det_map {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (polynomial_index_space_1 g)) (x : complex_coordinate_domain g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (holomorphic_subalgebra.value_1 x).toRingHom A

private theorem card_upper_triangular_indices_3 (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem matrix_of_coordinate_shift (x : polynomial_grid g → ℂ) (t : ℂ) (p : upper_triangular_indices g) :
    matrix_of_coordinates (x + t • Pi.single (some p) 1) = matrix_of_coordinates x + t • upper_triangular_basis_matrix p := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem theta_coordinate_apply (M : ℕ) (c : Der_100 g M) (x : complex_coordinate_domain g) :
    (theta_constant M c).1 x = x.1 none * theta_value_at_level M (matrix_of_coordinates x.1) c := by
  rw [theta_value_at_level, theta_value_eq_zero_shift]
  rfl

theorem theta_matrix_polynomial_eval (M : ℕ) (E : Fin g → Der_100 g M) (x : complex_coordinate_domain g) :
    (rank_index_polynomial M E).1 x = x.1 none ^ (g + 2) * theta_matrix_value M (matrix_of_coordinates x.1) E := by
  have wed_100 : ∀ F : polynomial_index_space_1 g, F.1 x = holomorphic_subalgebra.value_1 x F := fun _ => rfl
  rw [wed_100, rank_index_polynomial, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem polynomial_index_none_eq_zero (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) :
    holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single none 1) (polynomial_index_of_multiset s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphic_subalgebra.period_derivation_eq _ _
    (F := fun y => theta_partial_derivative s M (matrix_of_coordinates y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => theta_partial_derivative s M (matrix_of_coordinates (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => theta_partial_derivative s M (matrix_of_coordinates x.1) 0 c := by
    funext t
    simp [matrix_of_coordinates]
  exact h ▸ hasDerivAt_const _ _

theorem polynomial_index_pair_insert (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (p : upper_triangular_indices g) :
    holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single (some p) 1) (polynomial_index_of_multiset s M c) =
      (2 * Real.pi * I : ℂ) • polynomial_index_of_multiset (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphic_subalgebra.period_derivation_eq _ _
    (F := fun y => theta_partial_derivative s M (matrix_of_coordinates y) 0 c) (fun _ => rfl) x ?_
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  have h := has_deriv_theta_term s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [matrix_of_coordinate_shift]
  exact h

theorem single_distinguished_apply (t : polynomial_grid g) :
    holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (distinguished_polynomial_index g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphic_subalgebra.period_derivation_eq _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : polynomial_grid g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : polynomial_grid g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem theta_directional_derivative_formula (M : ℕ) (c : Der_100 g M) (t : polynomial_grid g) (x : complex_coordinate_domain g) :
    (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (theta_value_at_level M (matrix_of_coordinates x.1) c) fun p => period_upper_entry M (matrix_of_coordinates x.1) c p := by
  have hx : Siegel_1 (matrix_of_coordinates x.1) := x.2
  rw [theta_constant, Derivation.leibniz, single_distinguished_apply]
  cases t with
  | none =>
    rw [polynomial_index_none_eq_zero, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * theta_value_at_level M (matrix_of_coordinates x.1) c
    rw [one_mul, theta_value_at_level, theta_value_eq_zero_shift]
    rfl
  | some p =>
    rw [polynomial_index_pair_insert, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * period_upper_entry M (matrix_of_coordinates x.1) c p
    rw [period_upper_entry_eq_theta_partial M hx c p]
    show x.1 none * ((2 * Real.pi * I) * theta_partial_derivative (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (matrix_of_coordinates x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem frame_index_apply (M : ℕ) (f : Frame g M) (x : complex_coordinate_domain g) :
    (frame_index M f).1 x = x.1 none ^ matrix_size_bound_3 g * derivation_divergence M (matrix_of_coordinates x.1) f := by
  have blo_104 : (holomorphic_subalgebra.complement_jacobian fun s => theta_constant M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (upper_triangular_indices g) * derivation_divergence M (matrix_of_coordinates x.1) f := by
    rw [holomorphic_subalgebra.complement_jacobian, det_apply_eq_det_map]
    have hA : (Matrix.of fun s t : polynomial_grid g =>
        holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : polynomial_grid g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : polynomial_grid g => t.elim (theta_value_at_level M (matrix_of_coordinates x.1) (f s))
            fun p => period_upper_entry M (matrix_of_coordinates x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, theta_directional_derivative_formula]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have wed_100 : ∀ F : polynomial_index_space_1 g, F.1 x = holomorphic_subalgebra.value_1 x F := fun _ => rfl
  have hκ : holomorphic_subalgebra.value_1 x (distinguished_polynomial_index g) = x.1 none := rfl
  have hn : matrix_size_bound_3 g = Fintype.card (upper_triangular_indices g) + (2 * g + 3) := by
    rw [card_upper_triangular_indices_3, matrix_size_bound_3]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (upper_triangular_indices g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [wed_100, frame_index, combine_polynomial_indices, map_smul, map_mul, map_pow, hκ, ← wed_100, blo_104, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end w_arith.AbelianHeights_1
