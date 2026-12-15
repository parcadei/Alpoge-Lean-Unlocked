module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace cubic_substitution_ratio_is_cube

variable {K : Type} [Field K]

theorem map_103 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (x y : A) (p : K[X][X]) :
    g (aevalAeval x y p) = aevalAeval (g x) (g y) p := by
  have h := (aevalAevalEquiv K B).apply_symm_apply (g.comp (aevalAeval x y))
  rw [← AlgHom.comp_apply, ← h]
  simp

theorem eval_two_eq_aeval_aeval {A : Type} [CommRing A] [Algebra K A] (x y : A) (p : K[X][X]) :
    p.eval₂ (aeval x).toRingHom y = aevalAeval x y p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [eval₂_add, hp, hr, map_add]
  | monomial n a _ => simp [eval₂_mul, eval₂_pow]

theorem exists_constant_of_eq_algebra_map {z : RatFunc K} {a : K}
    (h : z ^ 3 = algebraMap K (RatFunc K) a) : ∃ r : K, z = algebraMap K (RatFunc K) r := by
  have hz : IsIntegral K[X] z :=
    ⟨X ^ 3 - C (C a), monic_X_pow_sub_C _ (by norm_num), by simp [h, RatFunc.algebraMap_C]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have hp : p ^ 3 = C a := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h
  have hd : p.natDegree = 0 := by
    have := congrArg natDegree hp
    rw [natDegree_pow, natDegree_C] at this
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

def mem_of_coordinate_extension (c : K) : RatFunc K := algebraMap K[X] (RatFunc K) (C c * X ^ 3)

theorem coordinate_extension_eq_mul_cube (c : K) : mem_of_coordinate_extension c = algebraMap K (RatFunc K) c * RatFunc.X ^ 3 := by
  simp [mem_of_coordinate_extension, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

theorem coordinate_not_constant {c : K} (hc : c ≠ 0) : ¬∃ a, mem_of_coordinate_extension c = RatFunc.C a := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f => f.num.natDegree) ha
  simp only [mem_of_coordinate_extension, RatFunc.num_algebraMap, RatFunc.num_C, natDegree_C] at this
  rw [natDegree_C_mul_X_pow 3 c hc] at this
  omega

theorem injective_aeval_coordinate {c : K} (hc : c ≠ 0) :
    Function.Injective (aeval (mem_of_coordinate_extension c) : K[X] →ₐ[K] RatFunc K) :=
  transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C _ (coordinate_not_constant hc))

def subst {c : K} (hc : c ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (mem_of_coordinate_extension c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (injective_aeval_coordinate hc))

theorem map_polynomial_substitution_3 {c : K} (hc : c ≠ 0) (p : K[X]) :
    subst hc (algebraMap K[X] (RatFunc K) p) = aeval (mem_of_coordinate_extension c) p := by
  rw [subst, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one,
    div_one]

abbrev to_rat_func_polynomial (R : K[X][X]) : (RatFunc K)[X] := R.map (algebraMap K[X] (RatFunc K))

theorem irreducible_rat_func_map {R : K[X][X]} (hm : R.Monic) (hi : Irreducible R) :
    Irreducible (to_rat_func_polynomial R) :=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hi

theorem eval_matrix_subst {R : K[X][X]} {c : K} (hc : c ≠ 0) {q : K[X]}
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    (to_rat_func_polynomial R).eval₂ (subst hc : RatFunc K →+* RatFunc K)
      (algebraMap K[X] (RatFunc K) q) = 0 := by
  have hcomp : ((subst hc : RatFunc K →+* RatFunc K).comp (algebraMap K[X] (RatFunc K))) =
      (aeval (mem_of_coordinate_extension c)).toRingHom := by
    exact RingHom.ext fun p => map_polynomial_substitution_3 hc p
  rw [eval₂_map, hcomp, eval_two_eq_aeval_aeval]
  have := map_103 (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (C c * X ^ 3) q R
  rw [h, map_zero] at this
  simpa [mem_of_coordinate_extension] using this.symm

variable {R : K[X][X]} {c : K} {q : K[X]}

def right_tensor_fraction_embedding (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    AdjoinRoot (to_rat_func_polynomial R) →ₐ[K] RatFunc K :=
  AdjoinRoot.liftAlgHom (to_rat_func_polynomial R) (subst hc) (algebraMap K[X] (RatFunc K) q) (eval_matrix_subst hc h)

theorem fraction_embedding_apply_variable (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    right_tensor_fraction_embedding hc h (AdjoinRoot.of (to_rat_func_polynomial R) RatFunc.X) = mem_of_coordinate_extension c := by
  rw [right_tensor_fraction_embedding, AdjoinRoot.liftAlgHom_of, ← RatFunc.algebraMap_X, map_polynomial_substitution_3, aeval_X]

theorem finrank_coordinate_eq_three (hc : c ≠ 0) : Module.finrank K⟮mem_of_coordinate_extension c⟯ (RatFunc K) = 3 := by
  rw [RatFunc.finrank_eq_max_natDegree, mem_of_coordinate_extension, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X_pow 3 c hc, natDegree_one]
  rfl

theorem polynomial_not_mem_coordinate_field (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) (hc : c ≠ 0)
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    algebraMap K[X] (RatFunc K) q ∉ K⟮mem_of_coordinate_extension c⟯ := by
  intro hq
  have hle : K⟮mem_of_coordinate_extension c⟯ ≤ (subst hc).fieldRange := by
    rw [adjoin_simple_le_iff]
    refine ⟨RatFunc.X, ?_⟩
    rw [← RatFunc.algebraMap_X]
    exact (map_polynomial_substitution_3 hc X).trans (aeval_X _)
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp (hle hq)
  have h0 := eval_matrix_subst hc h
  rw [← hg] at h0
  have h_loc_23187 : (subst hc : RatFunc K →+* RatFunc K) ((to_rat_func_polynomial R).eval g) = 0 := by
    rw [← eval₂_at_apply]; exact h0
  have scaled_root_bound : (to_rat_func_polynomial R).IsRoot g :=
    (map_eq_zero_iff _ (subst hc : RatFunc K →+* RatFunc K).injective).mp h_loc_23187
  have hirr := irreducible_rat_func_map hm hi
  have h1 := degree_eq_one_of_irreducible_of_root hirr scaled_root_bound
  rw [degree_eq_natDegree hirr.ne_zero, hm.natDegree_map] at h1
  norm_cast at h1
  omega

theorem surjective_right_tensor_fraction_embedding (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree)
    (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) : Function.Surjective (right_tensor_fraction_embedding hc h) := by
  have : Fact (Irreducible (to_rat_func_polynomial R)) := ⟨irreducible_rat_func_map hm hi⟩
  set F := K⟮mem_of_coordinate_extension c⟯
  set Q := algebraMap K[X] (RatFunc K) q
  have hfin : Module.finrank F (RatFunc K) = 3 := finrank_coordinate_eq_three hc
  have : FiniteDimensional F (RatFunc K) := Module.finite_of_finrank_pos (by omega)
  have hdvd : Module.finrank F F⟮Q⟯ ∣ 3 :=
    hfin ▸ ⟨_, (Module.finrank_mul_finrank F F⟮Q⟯ (RatFunc K)).symm⟩
  have eva_108 : Module.finrank F F⟮Q⟯ ≠ 1 := by
    rw [ne_eq, IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
    rintro ⟨y, hy⟩
    refine polynomial_not_mem_coordinate_field hm hi hd hc h ?_
    rw [show algebraMap K[X] (RatFunc K) q = Q from rfl, ← hy]
    exact y.2
  have h3 : Module.finrank F F⟮Q⟯ = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left eva_108
  have htop : F⟮Q⟯ = ⊤ := eq_of_le_of_finrank_eq le_top (by rw [h3, finrank_top', hfin])
  have hF : F ≤ (right_tensor_fraction_embedding hc h).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨_, fraction_embedding_apply_variable hc h⟩
  have hle : (F⟮Q⟯).restrictScalars K ≤ (right_tensor_fraction_embedding hc h).fieldRange := by
    rw [restrictScalars_adjoin, adjoin_le_iff]
    refine Set.union_subset (fun y hy => hF hy) ?_
    rw [Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root _, by simp [right_tensor_fraction_embedding, Q]⟩
  intro y
  have hy : y ∈ (F⟮Q⟯).restrictScalars K := by
    rw [mem_restrictScalars, htop]
    trivial
  exact AlgHom.mem_fieldRange.mp (hle hy)

theorem exists_cube_ratio (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) {c' : K}
    {q' : K[X]} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0)
    (h' : aevalAeval (C c' * X ^ 3) q' R = 0) : ∃ r : K, c = c' * r ^ 3 := by
  have : Fact (Irreducible (to_rat_func_polynomial R)) := ⟨irreducible_rat_func_map hm hi⟩
  obtain ⟨e, he⟩ := surjective_right_tensor_fraction_embedding hm hi hd hc' h' RatFunc.X
  have h1 : algebraMap K (AdjoinRoot (to_rat_func_polynomial R)) c' * e ^ 3 =
      AdjoinRoot.of (to_rat_func_polynomial R) RatFunc.X := by
    apply (right_tensor_fraction_embedding hc' h' : AdjoinRoot (to_rat_func_polynomial R) →+* RatFunc K).injective
    simp only [RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes, he, fraction_embedding_apply_variable, coordinate_extension_eq_mul_cube]
  have h2 := congrArg (right_tensor_fraction_embedding hc h) h1
  rw [map_mul, map_pow, AlgHom.commutes, fraction_embedding_apply_variable, coordinate_extension_eq_mul_cube] at h2
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have combined_constant_le : algebraMap K (RatFunc K) c' ≠ 0 := by simpa using hc'
  have hw : (right_tensor_fraction_embedding hc h e / RatFunc.X) ^ 3 = algebraMap K (RatFunc K) (c / c') := by
    rw [div_pow, map_div₀, div_eq_div_iff (pow_ne_zero 3 hX) combined_constant_le, mul_comm, h2]
  obtain ⟨r, hr⟩ := exists_constant_of_eq_algebra_map hw
  have h3 : algebraMap K (RatFunc K) (r ^ 3) = algebraMap K (RatFunc K) (c / c') := by
    rw [map_pow, ← hr, hw]
  have h4 := (algebraMap K (RatFunc K)).injective h3
  refine ⟨r, ?_⟩
  rw [h4]
  field_simp

end cubic_substitution_ratio_is_cube

theorem integral_extension_property_2 : cubic_substitution_ratio_is_cube := fun _ _ _ _ _ hm hi hd hc hc' h h' =>
  cubic_substitution_ratio_is_cube.exists_cube_ratio hm hi hd hc hc' h h'

end w_arith.Deduction_1.RationalValues_1
