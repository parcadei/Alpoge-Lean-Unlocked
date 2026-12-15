module
public import P.UpdatePairZero_M37905

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1.IntermediateFieldArithmetic_2
open MvPolynomial w_arith.V.SchemeSetting_1

variable {K : Type} [Field K] [CharZero K]

def specialize_four_variables (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem line_specialization_eq_aeval (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    specialize_four_variables a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem homogeneous_component_mem_kernel (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : specialize_four_variables a p = 0)
    (d : ℕ) : specialize_four_variables a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, specialize_four_variables a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, line_specialization_eq_aeval]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def con_100 (a : Fin 4 → K) (h0 : a 0 = 1) : HomogeneousPrimeIdeal ℚ where
  M := 3
  ideal := RingHom.ker (specialize_four_variables a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := homogeneous_component_mem_kernel a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, line_specialization_eq_aeval, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def constant_fraction_map : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem polynomial_embedding_injective : Function.Injective (constant_fraction_map (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def cone_fraction_map (a : Fin 4 → K) (h0 : a 0 = 1) : (con_100 a h0).bombieri_lang_data →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((con_100 a h0).M + 1)) ℚ ⧸ (con_100 a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (specialize_four_variables a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem cone_generator_eq_scalar_mul_variable (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    cone_fraction_map a h0 ((con_100 a h0).exists_geometric_bound_of_generators i) = constant_fraction_map (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold cone_fraction_map HomogeneousPrimeIdeal.exists_geometric_bound_of_generators
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (specialize_four_variables a) (Ideal.Quotient.mk (RingHom.ker (specialize_four_variables a)) (X i))) = _
  rw [RingHom.kerLift_mk, line_specialization_eq_aeval, aeval_X, map_mul]
  rfl

theorem cone_generator_ratio (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    cone_fraction_map a h0 ((con_100 a h0).exists_geometric_bound_of_generators i / (con_100 a h0).exists_geometric_bound_of_generators j) = constant_fraction_map (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, cone_generator_eq_scalar_mul_variable, cone_generator_eq_scalar_mul_variable, mul_div_mul_right _ _ hX, map_div₀]

theorem exists_constant_preimage (a : Fin 4 → K) (h0 : a 0 = 1) (z : (con_100 a h0).coordinate_field_of_two_families) : ∃ k, constant_fraction_map k = cone_fraction_map a h0 z := by
  let F : IntermediateField ℚ (con_100 a h0).bombieri_lang_data := ((constant_fraction_map (K := K)).fieldRange.comap (cone_fraction_map a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (con_100 a h0).coordinate_field_of_two_families ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (cone_generator_ratio a h0 i j).symm⟩)
  exact hF z.2

def cone_coordinate_scalar (a : Fin 4 → K) (h0 : a 0 = 1) (z : (con_100 a h0).coordinate_field_of_two_families) : K := (exists_constant_preimage a h0 z).choose

theorem normalized_polynomial_specialization (a : Fin 4 → K) (h0 : a 0 = 1) (z : (con_100 a h0).coordinate_field_of_two_families) :
    constant_fraction_map (cone_coordinate_scalar a h0 z) = cone_fraction_map a h0 z := (exists_constant_preimage a h0 z).choose_spec

def theta_polynomial_evaluation (a : Fin 4 → K) (h0 : a 0 = 1) : (con_100 a h0).coordinate_field_of_two_families →+* K where
  toFun := cone_coordinate_scalar a h0
  map_one' := polynomial_embedding_injective (by
    rw [normalized_polynomial_specialization, RingHom.map_one constant_fraction_map, OneMemClass.coe_one, RingHom.map_one (cone_fraction_map a h0)])
  map_mul' x y := polynomial_embedding_injective (by
    rw [normalized_polynomial_specialization, RingHom.map_mul constant_fraction_map, normalized_polynomial_specialization, normalized_polynomial_specialization, MulMemClass.coe_mul,
      RingHom.map_mul (cone_fraction_map a h0)])
  map_zero' := polynomial_embedding_injective (by
    rw [normalized_polynomial_specialization, RingHom.map_zero constant_fraction_map, ZeroMemClass.coe_zero, RingHom.map_zero (cone_fraction_map a h0)])
  map_add' x y := polynomial_embedding_injective (by
    rw [normalized_polynomial_specialization, RingHom.map_add constant_fraction_map, normalized_polynomial_specialization, normalized_polynomial_specialization, AddMemClass.coe_add,
      RingHom.map_add (cone_fraction_map a h0)])

theorem cone_coordinate_map_eq (a : Fin 4 → K) (h0 : a 0 = 1) (z : (con_100 a h0).coordinate_field_of_two_families) :
    constant_fraction_map (theta_polynomial_evaluation a h0 z) = cone_fraction_map a h0 z := normalized_polynomial_specialization a h0 z

theorem cone_generator_ratio_eq (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (con_100 a h0).exists_geometric_bound_of_generators i / (con_100 a h0).exists_geometric_bound_of_generators j ∈ (con_100 a h0).coordinate_field_of_two_families) :
    theta_polynomial_evaluation a h0 ⟨(con_100 a h0).exists_geometric_bound_of_generators i / (con_100 a h0).exists_geometric_bound_of_generators j, h⟩ = a i / a j :=
  polynomial_embedding_injective (by rw [cone_coordinate_map_eq, ← cone_generator_ratio])

end w_arith.Deduction_1.RationalValues_1.IntermediateFieldArithmetic_2
