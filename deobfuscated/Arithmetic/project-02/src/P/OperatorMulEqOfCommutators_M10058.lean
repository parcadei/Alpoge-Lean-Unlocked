import P.AevalPairEqEvalTwo_M00195
import P.IsUnitIffFinitePlaceEqOne_M49748
noncomputable section
namespace w_arith.EffectiveForm_1.IntegralPolynomialRelations_2
open MvPolynomial IntermediateFieldIndependence_2 IntermediateField

abbrev ope_100 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aeval_rename_swap {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename ope_100 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ ope_100 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem irreducible_rename_pair {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename ope_100 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ ope_100).toMulEquiv).2 hG

theorem rename_twice_eq_self (f : MvPolynomial (Fin 2) ℂ) : rename ope_100 (rename ope_100 f) = f := by
  rw [rename_rename]
  have : (ope_100 ∘ ope_100 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem dvd_of_rename_dvd {G H : MvPolynomial (Fin 2) ℂ} (h : rename ope_100 G ∣ rename ope_100 H) : G ∣ H := by
  have := map_dvd (rename ope_100 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [rename_twice_eq_self, rename_twice_eq_self] at this

theorem dyadic_valuation_eq {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem exists_coordinate_not_mem_base (C : ComplexFieldWithCoordinates) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.has_100.group_scheme_of_fiber_conditions
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem dvd_of_aeval_eq_zero (C : ComplexFieldWithCoordinates) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← dyadic_valuation_eq C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact dvd_of_irreducible_common_zero _ _ (transcendental_of_not_complex h1) hG h0 hH
  · obtain ⟨j, hj⟩ := exists_coordinate_not_mem_base C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply dvd_of_rename_dvd
    refine dvd_of_irreducible_common_zero (C.z 1) (C.z 0) (transcendental_of_not_complex hj) (irreducible_rename_pair hG) ?_ ?_
    · rw [aeval_rename_swap]; exact h0
    · rw [aeval_rename_swap]; exact hH

theorem variable_sub_constant_ne_zero (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem degree_of_other_variable_sub_const (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem degree_of_le_of_dvd {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem universal_height_bound (hG : Irreducible G) (exists_det_difference_representation : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (exists_weighted_homogeneous_monic_relation : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have trace_bound_of_entry_bounds : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := exists_complex_preimage_of_is_algebraic ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (exists_det_difference_representation _).1 (by simp [hc])
    have := degree_of_le_of_dvd hd (variable_sub_constant_ne_zero c) 0
    rw [degree_of_other_variable_sub_const] at this
    omega
  refine ⟨trace_bound_of_entry_bounds, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 trace_bound_of_entry_bounds
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← aeval_pair_eq_eval_two, dyadic_valuation_eq]
    exact (exists_det_difference_representation G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have h_mem_1482 : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [h_mem_1482] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem curve_function_field_of_plane_relation (hG : Irreducible G) (exists_det_difference_representation : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : IsCurveFunctionField ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, universal_height_bound z G hG exists_det_difference_representation htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := polynomial_from_coefficients G 0 hj
      simp [cont_diff_and_polynomial_of_linear_generators] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((is_unit_iff_finite_place_eq_one _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename ope_100 G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective ope_100) (p := G) 1
      rw [show ope_100 1 = 0 from rfl] at this
      rw [this]; exact h1
    have h_loc_19213 : ∀ f, aeval (z ∘ ope_100) f = 0 ↔ rename ope_100 G ∣ f := by
      intro f
      rw [← aeval_rename, exists_det_difference_representation]
      constructor
      · intro h; have := map_dvd (rename ope_100 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [rename_twice_eq_self] at this
      · intro h; have := map_dvd (rename ope_100 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [rename_twice_eq_self] at this
    have h_mem_1482 : adjoin ℂ (Set.range (z ∘ ope_100)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, universal_height_bound (z ∘ ope_100) (rename ope_100 G) (irreducible_rename_pair hG) h_loc_19213 h_mem_1482 hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem quotient_fraction_map_eq (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem aeval_gen_eq_zero_iff_dvd (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [quotient_fraction_map_eq, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem adjoin_range_gen : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← quotient_fraction_map_eq]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def fixed_pair_of_finite_monotone (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : ComplexFieldWithCoordinates :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    has_100 := curve_function_field_of_plane_relation (gen G) G hG (aeval_gen_eq_zero_iff_dvd G) (adjoin_range_gen G)
    z := gen G
    top := adjoin_range_gen G }

theorem canonical_pair_aeval_zero (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (fixed_pair_of_finite_monotone G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (aeval_gen_eq_zero_iff_dvd G G).2 dvd_rfl

end w_arith.EffectiveForm_1.IntegralPolynomialRelations_2
