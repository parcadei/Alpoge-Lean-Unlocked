import P.ExistsGeometricBoundOfGenerators_M55803
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace number_field_valuation_implication

theorem projective_kobayashi_chain_mono {N : ℕ} {S S' : Set (Space_1 N)} (h : S ⊆ S') {L : ℝ} {p q : Space_1 N}
    (hc : ProjectiveKobayashiChain S L p q) : ProjectiveKobayashiChain S' L p q := by
  induction hc with
  | refl p c hc0 => exact .refl p c hc0
  | step L p X a c hX h_loc_9068 ha hc0 _ ih =>
    exact .step L p X a c hX (fun z hz => h (h_loc_9068 z hz)) ha hc0 ih

theorem height_exceptional_set_mono {N : ℕ} {S S' Δ Δ' : Set (Space_1 N)} (hS : S' ⊆ S) (hΔ : Δ ⊆ Δ')
    (h : height_exceptional_set_condition S Δ) : height_exceptional_set_condition S' Δ' := by
  intro p hp q hq hpq
  rcases h p (hS hp) q (hS hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, projective_kobayashi_chain_mono hS hL.2⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hΔ h.1, hΔ h.2⟩

variable (k : IntermediateField ℚ ℂ) {M : ℕ} (y : Fin (M + 1) → ℂ)

def con_100 : MvPolynomial (Fin (M + 1)) k →ₐ[k] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

theorem cone_of_homogeneous {q : MvPolynomial (Fin (M + 1)) k} {d : ℕ} (hq : q.IsHomogeneous d) :
    con_100 k y q = Polynomial.C (aeval y q) * Polynomial.X ^ d := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v wed_100 => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ v.support, v i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (mem_support_iff.mp wed_100)
  simp only [con_100, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  ring

theorem cone_homogeneous_component (p : MvPolynomial (Fin (M + 1)) k) (i : ℕ) :
    con_100 k y (homogeneousComponent i p) =
      Polynomial.C (aeval y (homogeneousComponent i p)) * Polynomial.X ^ i :=
  cone_of_homogeneous k y (homogeneousComponent_isHomogeneous i p)

theorem cone_coeff_eq_eval_homogeneous_component (p : MvPolynomial (Fin (M + 1)) k) (d : ℕ) :
    (con_100 k y p).coeff d = aeval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [cone_homogeneous_component, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at h; omega), map_zero]

theorem mem_cone_ker_of_homogeneous_vanishing {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f = 0) : f ∈ RingHom.ker (con_100 k y) := by
  rw [RingHom.mem_ker, cone_of_homogeneous k y hf, hy, map_zero, zero_mul]

theorem homogeneous_component_mem_cone_ker {p : MvPolynomial (Fin (M + 1)) k}
    (hp : p ∈ RingHom.ker (con_100 k y)) (d : ℕ) : homogeneousComponent d p ∈ RingHom.ker (con_100 k y) := by
  refine mem_cone_ker_of_homogeneous_vanishing k y (homogeneousComponent_isHomogeneous d p) ?_
  rw [← cone_coeff_eq_eval_homogeneous_component, RingHom.mem_ker.mp hp, Polynomial.coeff_zero]

theorem homogeneous_not_mem_cone_ker_of_aeval_ne_zero {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f ≠ 0) : f ∉ RingHom.ker (con_100 k y) := by
  rw [RingHom.mem_ker, cone_of_homogeneous k y hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hy) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {y} {b : Fin (M + 1)}

theorem variable_not_mem_cone_ker_of_eq_one (hb : y b = 1) : X b ∉ RingHom.ker (con_100 k y) :=
  homogeneous_not_mem_cone_ker_of_aeval_ne_zero k y (isHomogeneous_X k b) (by simp [hb])

def matrix_bound_of_analytic_bound (hb : y b = 1) : HomogeneousPrimeIdeal k where
  M := M
  ideal := RingHom.ker (con_100 k y)
  isPrime := RingHom.ker_isPrime _
  homogeneous _ hp d := homogeneous_component_mem_cone_ker k y hp d
  relevant := ⟨b, variable_not_mem_cone_ker_of_eq_one k hb⟩


abbrev polynomial_extension_data : Type := FractionRing (Polynomial ℂ)

variable {k}

def quotient_chart_hom (hb : y b = 1) :
    MvPolynomial (Fin ((matrix_bound_of_analytic_bound k hb).M + 1)) k ⧸ (matrix_bound_of_analytic_bound k hb).ideal →ₐ[k] polynomial_extension_data :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) polynomial_extension_data).comp (Ideal.kerLiftAlg (con_100 k y))

theorem quotient_chart_hom_injective (hb : y b = 1) : Function.Injective (quotient_chart_hom (k := k) hb) :=
  (IsFractionRing.injective (Polynomial ℂ) polynomial_extension_data).comp (Ideal.kerLiftAlg_injective _)

def lift (hb : y b = 1) : (matrix_bound_of_analytic_bound k hb).bombieri_lang_data →ₐ[k] polynomial_extension_data :=
  IsFractionRing.liftAlgHom (quotient_chart_hom_injective (k := k) hb)

variable (k) in
def regular_level_log_bounds : ℂ →ₐ[k] polynomial_extension_data :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) polynomial_extension_data).comp (Polynomial.CAlgHom)

theorem regular_level_eq_algebra_map_constant (z : ℂ) : regular_level_log_bounds k z = algebraMap (Polynomial ℂ) polynomial_extension_data (Polynomial.C z) := rfl

theorem map_linear_polynomial (hb : y b = 1) (i : Fin (M + 1)) : lift hb ((matrix_bound_of_analytic_bound k hb).exists_geometric_bound_of_generators i) =
    algebraMap (Polynomial ℂ) polynomial_extension_data (Polynomial.C (y i) * Polynomial.X) := by
  unfold lift HomogeneousPrimeIdeal.exists_geometric_bound_of_generators
  refine (IsFractionRing.lift_algebraMap (g := (quotient_chart_hom (k := k) hb).toRingHom)
    (quotient_chart_hom_injective (k := k) hb) _).trans ?_
  change algebraMap (Polynomial ℂ) polynomial_extension_data
    (Ideal.kerLiftAlg (con_100 k y) (Ideal.Quotient.mk (RingHom.ker (con_100 k y)) (X i))) = _
  rw [Ideal.kerLiftAlg_mk]
  simp [con_100]

theorem lift_generator_ratio (hb : y b = 1) (i j : Fin (M + 1)) :
    lift hb ((matrix_bound_of_analytic_bound k hb).exists_geometric_bound_of_generators i / (matrix_bound_of_analytic_bound k hb).exists_geometric_bound_of_generators j) = regular_level_log_bounds k (y i) / regular_level_log_bounds k (y j) := by
  have hX : algebraMap (Polynomial ℂ) polynomial_extension_data Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.X_ne_zero
  rw [map_div₀, map_linear_polynomial, map_linear_polynomial, regular_level_eq_algebra_map_constant, regular_level_eq_algebra_map_constant, map_mul, map_mul,
    mul_div_mul_right _ _ hX]

theorem lift_coordinate_field_eq_map_adjoin (hb : y b = 1) : (matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families.map (lift hb) =
    (IntermediateField.adjoin k (Set.range y)).map (regular_level_log_bounds k) := by
  rw [HomogeneousPrimeIdeal.coordinate_field_of_two_families, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, -, rfl⟩, rfl⟩
    erw [lift_generator_ratio]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨y i, ⟨i, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨y j, ⟨j, rfl⟩, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, b, variable_not_mem_cone_ker_of_eq_one k hb, rfl⟩, ?_⟩
    erw [lift_generator_ratio]
    rw [hb, map_one, div_one]

def option_equiv_marked_label (hb : y b = 1) : (matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families ≃ₐ[k] IntermediateField.adjoin k (Set.range y) :=
  ((IntermediateField.equivMap _ (lift hb)).trans
    (IntermediateField.equivOfEq (lift_coordinate_field_eq_map_adjoin hb))).trans
    (IntermediateField.equivMap _ (regular_level_log_bounds k)).symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable (k y) in
theorem exists_transcendence_degree_bound : ∃ n, HasTrdeg_1 k (IntermediateField.adjoin k (Set.range y)) n := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range y)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range y, rfl⟩)
  have : FaithfulSMul k (Algebra.adjoin k (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (Algebra.adjoin k (Set.range y))
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg ▸ trdeg_lt_aleph0_of_finiteType)
  exact ⟨Nat.card s, _,
    (hs.algebraMap_comp (A := IntermediateField.adjoin k (Set.range y))).comp_equiv
      (Finite.equivFin s).symm⟩

end number_field_valuation_implication

theorem number_field_valuation_condition_holds_2 : number_field_valuation_implication := by
  intro hMod h_loc_2020 k _ N S Δ y b e h h_loc_1195 hb hS hh hΔ hyh
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  open number_field_valuation_implication in
  obtain ⟨n, s, hs⟩ := exists_transcendence_degree_bound k y
  have hV : HasTrdeg_1 k (number_field_valuation_implication.matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families n :=
    ⟨_, (number_field_valuation_implication.option_equiv_marked_label hb).symm.isTranscendenceBasis hs⟩
  have : CharZero (number_field_valuation_implication.matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hG : 0 < n → field_extension_degree_condition_1 k (number_field_valuation_implication.matrix_bound_of_analytic_bound k hb).coordinate_field_of_two_families n :=
    fun form_nonneg_of_mem => hMod k (number_field_valuation_implication.matrix_bound_of_analytic_bound k hb) n e h form_nonneg_of_mem hV hh
      (number_field_valuation_implication.homogeneous_not_mem_cone_ker_of_aeval_ne_zero k y hh hyh)
      (number_field_valuation_implication.height_exceptional_set_mono
        (fun x hx => hS x hx.1 fun _ f hf hfy => hx.2 f (number_field_valuation_implication.mem_cone_ker_of_homogeneous_vanishing k y hf hfy))
        (fun x hx => hΔ x hx) h_loc_1195)
  exact h_loc_2020.2 _ _ (number_field_valuation_implication.option_equiv_marked_label hb).toRingEquiv (h_loc_2020.1 k _ n hV hG)

end w_arith.SearchHeights_1
