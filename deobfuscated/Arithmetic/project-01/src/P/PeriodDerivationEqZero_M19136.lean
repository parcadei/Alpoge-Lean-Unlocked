module
public import P.ThetaCoordinateApply_M16806
import P.ThetaTermTranslate_M91051

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w_arith.AnalyticHypotheses TopologicalSpace

abbrev period_matrix_index_type (g : ℕ) := polynomial_grid g ⊕ Option (Fin g)

def period_domain_open (g : ℕ) : Opens (period_matrix_index_type g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ complex_coordinate_domain g},
    (complex_coordinate_domain g).isOpen.preimage (f := fun (x : period_matrix_index_type g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev matrix_index_family_3 (g : ℕ) := holomorphic_subalgebra (period_domain_open g)

instance : IsDomain (matrix_index_family_3 g) := by
  refine holomorphic_subalgebra.holomorphic_subalgebra_is_domain (fun x hx y hy a b ha hb hab => convex_siegel_domain_1 hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def polynomial_algebra_map (g : ℕ) : polynomial_index_space_1 g →ₐ[ℂ] matrix_index_family_3 g :=
  holomorphic_subalgebra.torus_approximation_of_linear_maps (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem smooth_theta_partial (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : period_matrix_index_type g → ℂ =>
      theta_partial_derivative s M (matrix_of_coordinates fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (period_domain_open g) := by
  have hf : ContDiff ℂ ∞ (fun x : period_matrix_index_type g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : period_matrix_index_type g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (period_domain_open g) {x | Siegel_1 (symmetric_matrix_of_upper x.1)} := fun x hx => hx
  exact ((theta_term_regular_on_siegel_domain s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def standard_matrix_index (g : ℕ) : matrix_index_family_3 g := holomorphic_subalgebra.of_cont_diff_on (fun x => x (.inr none)) (by fun_prop)

def rank_condition_matrix_data (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : Der_100 g M) : matrix_index_family_3 g :=
  holomorphic_subalgebra.of_cont_diff_on _ (smooth_theta_partial s M c r)

def theta_period_value (M : ℕ) (c : Der_100 g M) : matrix_index_family_3 g := standard_matrix_index g * rank_condition_matrix_data 0 M 1 c

def matrix_family_coordinate_derivation (j : Fin g) : Derivation ℂ (matrix_index_family_3 g) (matrix_index_family_3 g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inr (some j)) 1)

def grid_derivation_1 (t : polynomial_grid g) : Derivation ℂ (matrix_index_family_3 g) (matrix_index_family_3 g) :=
  holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inl t) 1)

private theorem restrict_add_single_left (x : period_matrix_index_type g → ℂ) (u : ℂ) (t : polynomial_grid g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : period_matrix_index_type g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem left_coords_add_single_right (x : period_matrix_index_type g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : period_matrix_index_type g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem coordinate_matrix_add_single (y : polynomial_grid g → ℂ) (t : ℂ) (p : upper_triangular_indices g) :
    matrix_of_coordinates (y + t • Pi.single (some p) 1) = matrix_of_coordinates y + t • upper_triangular_basis_matrix p := by
  simp only [matrix_of_coordinates, symmetric_matrix_of_upper, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem period_derivation_eq_zero (v : period_matrix_index_type g → ℂ) (f : matrix_index_family_3 g)
    {F : (period_matrix_index_type g → ℂ) → ℂ}
    (h : ∀ x : period_domain_open g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    holomorphic_subalgebra.period_derivation (period_domain_open g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine holomorphic_subalgebra.period_derivation_eq _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem eval_restrict_left_coordinates (F : polynomial_index_space_1 g) (x : period_domain_open g) :
    (polynomial_algebra_map g F).1 x = holomorphic_subalgebra.exists_countable_compatible_extension F fun s => x.1 (.inl s) :=
  (holomorphic_subalgebra.extend_apply_coe_1 F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem polynomial_algebra_map_injective_1 : Function.Injective (polynomial_algebra_map g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : matrix_index_family_3 g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem coordinate_derivation_map_eq_zero (j : Fin g) (F : polynomial_index_space_1 g) : matrix_family_coordinate_derivation j (polynomial_algebra_map g F) = 0 := by
  rw [matrix_family_coordinate_derivation, Derivation.smul_apply, period_derivation_eq_zero _ _
    (F := fun y => holomorphic_subalgebra.exists_countable_compatible_extension F fun s => y (.inl s)) (eval_restrict_left_coordinates F)
    fun x t => by rw [left_coords_add_single_right], smul_zero]

theorem coordinate_derivation_period (t : polynomial_grid g) (F : polynomial_index_space_1 g) :
    grid_derivation_1 t (polynomial_algebra_map g F) =
      polynomial_algebra_map g (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ complex_coordinate_domain g := x.2
  refine holomorphic_subalgebra.period_derivation_eq _ _
    (F := fun y => holomorphic_subalgebra.exists_countable_compatible_extension F fun s => y (.inl s)) (eval_restrict_left_coordinates F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : polynomial_grid g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : polynomial_grid g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (holomorphic_subalgebra.exists_countable_compatible_extension F) (fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : polynomial_grid g → ℂ)) := by
    simpa using (holomorphic_subalgebra.differentiable_at_extension F hx).hasFDerivAt
  simp only [restrict_add_single_left]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem coordinate_derivation_period_matrix (j : Fin g) : matrix_family_coordinate_derivation j (standard_matrix_index g) = 0 := by
  rw [matrix_family_coordinate_derivation, Derivation.smul_apply, period_derivation_eq_zero _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem grid_derivation_eq_zero (t : polynomial_grid g) : grid_derivation_1 t (standard_matrix_index g) = 0 := by
  exact period_derivation_eq_zero _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem coordinate_derivation_cons (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) :
    matrix_family_coordinate_derivation j (rank_condition_matrix_data s M 1 c) = rank_condition_matrix_data (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel_1 (matrix_of_coordinates fun t => x.1 (.inl t)) := x.2
  have hD : (holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inr (some j)) 1) (rank_condition_matrix_data s M 1 c)).1 x =
      2 * Real.pi * I * (rank_condition_matrix_data (j ::ₘ s) M 1 c).1 x := by
    refine holomorphic_subalgebra.period_derivation_eq _ _ (F := fun y =>
      theta_partial_derivative s M (matrix_of_coordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := theta_multiderivative_directional_derivative s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [theta_partial_derivative, left_coords_add_single_right]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, theta_partial_derivative, rank_condition_matrix_data, holomorphic_subalgebra.of_cont_diff_on]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (holomorphic_subalgebra.period_derivation (period_domain_open g) (Pi.single (.inr (some j)) 1) (rank_condition_matrix_data s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem rank_derivative_none_eq_zero (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) :
    grid_derivation_1 none (rank_condition_matrix_data s M 1 c) = 0 := by
  refine period_derivation_eq_zero _ _ (F := fun y =>
    theta_partial_derivative s M (matrix_of_coordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [restrict_add_single_left]
  simp [matrix_of_coordinates]

theorem rank_derivative_some (p : upper_triangular_indices g) (s : Multiset (Fin g)) (M : ℕ)
    (c : Der_100 g M) : grid_derivation_1 (some p) (rank_condition_matrix_data s M 1 c) =
      (2 * Real.pi * I : ℂ) • rank_condition_matrix_data (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel_1 (matrix_of_coordinates fun t => x.1 (.inl t)) := x.2
  refine holomorphic_subalgebra.period_derivation_eq _ _ (F := fun y =>
    theta_partial_derivative s M (matrix_of_coordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := has_deriv_theta_term s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [theta_partial_derivative, restrict_add_single_left, coordinate_matrix_add_single]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem rank_data_zero_eq_polynomial (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) :
    rank_condition_matrix_data s M 0 c = polynomial_algebra_map g (polynomial_index_of_multiset s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show theta_partial_derivative s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = theta_partial_derivative s M _ 0 c
  rw [zero_smul]

theorem theta_period_ne_zero (M : ℕ) (c : Der_100 g M) : theta_period_value M c ≠ 0 := by
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  have hτ : Siegel_1 (symmetric_matrix_of_upper t) := ht
  obtain ⟨z₀, hz₀⟩ := exists_theta_term_ne_zero hτ
  have key := theta_term_translate hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - symmetric_matrix_of_upper t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (symmetric_matrix_of_upper t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : period_matrix_index_type g → ℂ) ∈ period_domain_open g := hτ
  intro h
  have h1 := congrArg (fun f : matrix_index_family_3 g => f.1 ⟨_, hx⟩) h
  have com_102 : (theta_period_value M c).1 ⟨_, hx⟩ = theta_multiderivative_term 0 (symmetric_matrix_of_upper t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - symmetric_matrix_of_upper t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * theta_partial_derivative 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, theta_partial_derivative]
    congr 1
    funext j
    simp [hw]
  have eva_108 : (theta_period_value M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [com_102, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact eva_108 h1

end w_arith.AbelianHeights_1
