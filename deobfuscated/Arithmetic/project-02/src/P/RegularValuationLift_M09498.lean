module
public import P.FunctionalSubLeOfReplacement_M48696
public import P.ExistsDecompositionWithBoundedRemainde_M20935

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] [IsAlgClosed k] [Mie_100 k K]

omit [CharP K p] [IsAlgClosed k] in
structure RegularValuationLift (M : LocalReductionData p k K A) (E : α → A) where
  lift : PadicComplexValuation k K → M.Lift
  isRegular : ∀ P, M.plane_parametrization_condition E P (lift P)
  lift_coord_mem : (fun P => (lift P).compare_local_measure_profiles M.coord) ∈ valuation_algebra_map k K

variable {M : LocalReductionData p k K A} {E : α → A}

omit [CharP K p] in
theorem nonempty_regular_valuation_lift [Finite α] (h : ∀ P : PadicComplexValuation k K, ∃ φ : M.Lift, M.plane_parametrization_condition E P φ) :
    Nonempty (RegularValuationLift M E) := by
  classical
  obtain ⟨φ₀⟩ := M.reduction_data_nonempty
  let L : PadicComplexValuation k K → M.Lift := fun P => if M.plane_parametrization_condition E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.plane_parametrization_condition E P (L P) := fun P => by
    by_cases hP : M.plane_parametrization_condition E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : PadicComplexValuation k K | ¬P.1 ((L P).compare_local_measure_profiles M.coord - φ₀.compare_local_measure_profiles M.coord) ≤ 1}.Finite := by
    refine (LocalReductionData.finite_bad_plane_valuations (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (mem_valuation_algebra_of_finite_exceptions hfin) (constant_mem_valuation_algebra (φ₀.compare_local_measure_profiles M.coord)) using 1
  funext P
  simp

namespace RegularValuationLift
variable (F : RegularValuationLift M E)

def valuation_evaluation : PadicComplexValuation k K → K := fun P => (F.lift P).compare_local_measure_profiles M.coord

omit [CharP K p] in
theorem valuation_element_mem : F.valuation_evaluation ∈ valuation_algebra_map k K := F.lift_coord_mem

def valuation_coefficient (h : K) : k := valuation_scalar_value k M.exists_valuation_adapted_coordinates (h • F.valuation_evaluation)

variable (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates)
include hx

omit [CharP K p] in
theorem local_functional_add (h h' : K) : F.valuation_coefficient (h + h') = F.valuation_coefficient h + F.valuation_coefficient h' := by
  unfold valuation_coefficient
  rw [add_smul, valuation_scalar_add hx (Submodule.smul_mem _ h F.valuation_element_mem) (Submodule.smul_mem _ h' F.valuation_element_mem)]

omit [CharP K p] in
theorem local_functional_smul (c : k) (h : K) : F.valuation_coefficient (c • h) = c * F.valuation_coefficient h := by
  unfold valuation_coefficient
  rw [smul_assoc, valuation_scalar_smul hx (Submodule.smul_mem _ h F.valuation_element_mem)]

variable (hc : ∀ P : PadicComplexValuation k K, M.relative_derivation_value_attainment E P)
include hc

theorem adapted_coordinate_field_condition : local_approximation_condition_1 k p M.exists_valuation_adapted_coordinates F.valuation_evaluation :=
  ⟨F.lift_coord_mem, fun P => LocalReductionData.plane_parametrization_condition.frobenius_scaled_sum_le hx (hc P) (F.isRegular P)⟩

theorem adapted_polynomial_independent (F' : RegularValuationLift M E) {h : K} (hh : h ∈ power_span_1 k M.exists_valuation_adapted_coordinates (p + 1)) :
    F.valuation_coefficient h = F'.valuation_coefficient h := by
  have hmem : h • F.valuation_evaluation - h • F'.valuation_evaluation ∈ period_map_absolute_value_bound (relative_derivation_at k M.exists_valuation_adapted_coordinates) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • relative_derivation_at k M.exists_valuation_adapted_coordinates) P) := mem_divisor_space_iff.1 hh P
    have h2 := LocalReductionData.plane_parametrization_condition.functional_sub_le_of_replacement hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • relative_derivation_at k M.exists_valuation_adapted_coordinates) P) *
          WithZero.exp (-(p * relative_derivation_at k M.exists_valuation_adapted_coordinates P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold valuation_coefficient
  rw [← sub_eq_zero,
    ← valuation_scalar_value_sub hx (Submodule.smul_mem _ h F.valuation_element_mem) (Submodule.smul_mem _ h F'.valuation_element_mem),
    valuation_scalar_value_eq_zero hx hmem]

theorem power_span_valuation_bound {h : K} (hh : h ∈ power_span_1 k M.exists_valuation_adapted_coordinates (p + 1)) {u : A} (hu : valuation_tuple_condition k (M.red u))
    {ψ : PadicComplexValuation k K → M.Lift} (hψ : ∀ P, M.plane_parametrization_condition E P (ψ P)) (hfin : {P | (ψ P).compare_local_measure_profiles u ≠ 0}.Finite) :
    F.valuation_coefficient h =
      valuation_scalar_value k (M.red u) ((h / rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u) ^ (p + 1)) • fun P => (ψ P).compare_local_measure_profiles u) := by
  have hu' : rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u) ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 hu
  have hd : rat_func_derivation k M.exists_valuation_adapted_coordinates M.exists_valuation_adapted_coordinates = 1 := rat_func_derivation_self_1 hx
  obtain ⟨h_loc_8038, h_mem_525⟩ := M.exists_lift_vanishing hu'
  have key : ∀ P, (ψ P).compare_local_measure_profiles u =
      rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u) ^ p * ((ψ P).compare_local_measure_profiles M.coord - h_loc_8038.compare_local_measure_profiles M.coord) := fun P => by
    have := M.lift_comparison_sub_formula hd h_loc_8038 (ψ P) u
    rwa [h_mem_525, sub_zero] at this
  have h_loc_13710 : {P : PadicComplexValuation k K | ¬P.1 ((ψ P).compare_local_measure_profiles M.coord - h_loc_8038.compare_local_measure_profiles M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : RegularValuationLift M E := ⟨ψ, hψ, by
    convert add_mem (mem_valuation_algebra_of_finite_exceptions h_loc_13710) (constant_mem_valuation_algebra (h_loc_8038.compare_local_measure_profiles M.coord)) using 1
    funext P
    simp⟩
  rw [F.adapted_polynomial_independent hx hc G hh, valuation_scalar_change_parameter hx hu]
  have h_loc_24996 : rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u) • (h / rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).compare_local_measure_profiles u) = h • G.valuation_evaluation - fun _ => h * h_loc_8038.compare_local_measure_profiles M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, valuation_evaluation, G]
    field_simp
    ring
  rw [h_loc_24996, valuation_scalar_value_sub hx (Submodule.smul_mem _ h G.valuation_element_mem) (constant_mem_valuation_algebra _), valuation_scalar_const hx, sub_zero]
  rfl

end RegularValuationLift
end w_arith.scalar_extension_condition_1
