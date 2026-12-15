import P.HeightGrowthBoundsMono_M77963
import P.HypersurfaceSizeCondition_M94070
import P.TendstoOfFlatValuationTransfer_M60153
import P.TrdegOfIndependentCoordinatePolynomial_M93026

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.PolynomialEvaluation_10
open finite_scale_index Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [WeightedAutomorphyFactor ℝ α] {f : α → ℝ}
class Int_100 (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.arithmetic_function_family_of_intertwining j ∧ ∀ i, |p.coeff i| ≤ s.arithmetic_function_family_of_intertwining j
instance aeval_option_map_of_fixed {p : ℤ[X]} [u : Int_100 s p i] [h : PadicComplexValuation ℝ s f j] : PadicComplexValuation ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) j := ⟨h.c⟩
  have : ScaleDominates s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, ScaleDominates s (p.coeff k).natAbs i := fun k => .valuation_lifting_of_independent_triple (u.h.2 k)
  (inferInstance : PadicComplexValuation ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.symplectic_similitude_restriction fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance valuation_matrix_aeval {G : transform_compatible n ℤ[X]} [∀ x y, Int_100 s (G x y) i] [h : PadicComplexValuation ℝ s f j] : PadicComplexValuation ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .exists_invertible_matrix_of_embeddings h.up.c fun x y => aeval_option_map_of_fixed (p := G x y)
end

variable {D : IsHypersurfacePresentation} {R b : ℕ} {F : ℕ → ℕ}
theorem exists_bounded_coordinate_translates (s : HeightGrowthBounds D R) : ∃ a : Fin (D.n + 1) → complex_coordinate_condition D.n ℤ, (∀ l, (∃ x ∈ D.X, fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 s.1) (unary_relation_complexity_bound (coordinate_row_pairing s.1) 100) (con_100 D) (NumberFieldPolynomials_5.iterate_bound_add (j := 1) (k := 100)).le
  have t := NumberFieldPolynomials_5.ad s.1 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter s.1 (j := 101) le_rfl le_rfl) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → complex_coordinate_condition D.n ℤ} {G : Fin (D.n + 1) → transform_compatible D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, indexed_polynomial_row.BoundedPolynomialMatrixData D (a l) R (G l) (q l) (μ l))
include c
theorem pointed_algebra_of_box_approximation (s : HeightGrowthBounds D R) : PointedDifferentialAlgebra (A 150 R) (RationalBoxApproximation R G q) := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  have : ∀ l, Int_100 (coordinate_row_pairing s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, Int_100 (coordinate_row_pairing s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold RationalBoxApproximation
  exact unary_relation_complexity_bound (coordinate_row_pairing s.1) 150
omit c
theorem exi_107 (g : GradedFractionGenerators F) (e : hypersurface_size_condition_1 F) : weighted_atlas_transform (mem_succ_of_bounded_iteration F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := exists_bounded_coordinate_translates s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => valuation_derivation_principle.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (iterate_mono_3 g R (i := 0)))
  have t := height_growth_bounds_iterate g s 13
  have : DomainScaleBound (coordinate_row_pairing t.1) D 0 := ⟨t⟩
  exact (matrix_bound_of_compatible_representation c (u := (coordinate_row_pairing t.1).arithmetic_function_family_of_intertwining 151) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations t.1 (a := 1) (j := 151) (by omega))
    (prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 t.1) (pointed_algebra_of_box_approximation c t) (eventually_rational_box_approximation c sp) (NumberFieldPolynomials_5.iterate_bound_add (j := 1) (k := 150)).le)
    ((o097893 (coordinate_row_pairing t.1) _ 170).trans ((iterate_mono_3 g R (j := 170) (k := 40)).trans (iterate_le_of_le_ninety_nine g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (weierstrass_bound_mono (J.iterate_le_succ_level g (a := 0) (by omega) R) m)⟩

end PolynomialMethods.multivariate_polynomial_condition_29.PolynomialEvaluation_10
