import P.ExistsPlaneCoordinates_M87666
import P.MapHahnSingle_M49109

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1)

def eval_nested_mv_polynomial {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem weight_pairing_mem_filtered_piece (exists_valuation_comparison_family : DifferentialExactnessHypotheses) {g : ℕ} {C : FixedPairDecomposition ℂ g} (hC : C.theta_value_entry_nonvanishing) (i : Fin g) : weight_pairing_of_twisted_conjugacy C i ∈ filtered_piece_le_homogeneous_image C.ring :=
  ((exists_valuation_comparison_family g C hC).2.1 _).2 (by simp [(exists_valuation_comparison_family g C hC).1])

theorem exists_period_function_family (e : ArithmeticProductHypotheses) (exists_valuation_comparison_family : DifferentialExactnessHypotheses) (du : dedekind_arithmetic_condition) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → FixedPairDecomposition ℂ g}
    (hC : ∀ p, (C p).theta_value_entry_nonvanishing ∧ (C p).RelatedMatrixImages ∧ (C p).card_mul_error_le = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → GaloisEquivariantPlaneData (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        QuadraticAlgebraPresentation φ f (u p) ∧ (∀ i, PeriodicSubmodule φ (a i) D (weight_pairing_of_twisted_conjugacy (C p) i)) ∧ (∃ T, E.eval₂ (eval_nested_mv_polynomial S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (eval_nested_mv_polynomial S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (eval_nested_mv_polynomial S p) T ≠ 0 ∧
          ∀ w ∈ homogeneous_system_of_integral_extension φ T, (∑ j, (N i j).eval₂ (eval_nested_mv_polynomial S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (eval_nested_mv_polynomial S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.differential_extension_1 g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, is_unit_of_matrix_base_change⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (eval_nested_mv_polynomial S p) := funext fun p => (is_unit_of_matrix_base_change p).symm
  let φ (p : P) : (C₀.map (eval_nested_mv_polynomial S p)).ring := ⟨_, family_mem_ring _ (2 * g)⟩
  let f (p : P) : (C₀.map (eval_nested_mv_polynomial S p)).ring := ⟨_, family_mem_ring _ (2 * g + 1)⟩
  have mat_106 : ∀ p, QuadraticAlgebraPresentation (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (eval_nested_mv_polynomial S p) = monic_of_monic_specializations (u p).2 := fun p => by
    simp only [D, monic_of_monic_specializations, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.field_differential_condition.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, PeriodicSubmodule (φ p) a (D.map (eval_nested_mv_polynomial S p)) (weight_pairing_of_twisted_conjugacy (C₀.map (eval_nested_mv_polynomial S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (mat_106 p).1 (mat_106 p).2.1).1 (weight_pairing_mem_filtered_piece exists_valuation_comparison_family (hC p).1 i).2).1 _
      (hD p ▸ (mat_106 p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, eval_nested_mv_polynomial S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => normalized_gap_specialization e.bounded_height_interpolation hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.intermediate_field_differential_condition_6 g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (family_mem_ring _ _) (family_mem_ring _ _)
    (laurent_condition_of_not_mem e.bounded_height_interpolation hV le_rfl) (laurent_condition_of_not_mem e.bounded_height_interpolation hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := exists_plane_coordinates hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, exists_weighted_homogeneous_monic_relation⟩ := (e.finite_coordinate_condition_8 _ g _ (φ p) (f p) (hA p) hk (mat_106 p).1 (mat_106 p).2.1).2.2.2 _ (u p) (mat_106 p).2.2.1
  have hle_121 := fun T => hE (eval_nested_mv_polynomial S p) _ (u p) T rfl (exists_weighted_homogeneous_monic_relation T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, mat_106 p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((monic_of_monic_specializations (u p).2).finite_setOfPred_isRoot (specialization_monic _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((hle_121 T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, hle_121] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (eval_nested_mv_polynomial S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (mat_106 p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
