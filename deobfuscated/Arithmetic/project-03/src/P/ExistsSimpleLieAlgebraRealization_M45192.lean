module
public import P.InjectivePolynomialEmbedding_M11551
public import P.FieldIdealCondition_M70346
public import P.FramedConeData_M42305
public import P.CountableFiniteTypeAlgebra_M23466
public import P.BaseChangeNonZeroDivisor_M87506
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace WeightedGenerators

variable (P : WeightedGenerators g M)

private theorem approximation_ideal_is_prime : P.valuation_approximation_of_dedekind.IsPrime := RingHom.ker_isPrime _

attribute [local instance] approximation_ideal_is_prime

private def integer_matrix_to_field : P.exists_factor_cyclic_quotient →ₐ[ℤ] relative_polynomial g :=
  Ideal.Quotient.liftₐ P.valuation_approximation_of_dedekind (aeval P.standard_monomial) fun G hG => (P.mem_ideal_iff_aeval_eq_zero G).1 hG

private theorem map_away_mk (G : MvPolynomial P.sta_100 ℤ) :
    P.integer_matrix_to_field (Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) = aeval P.standard_monomial G := rfl

private theorem integer_matrix_map_injective_1 : Function.Injective P.integer_matrix_to_field :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.mem_ideal_iff_aeval_eq_zero G).2 hx)

private instance char_zero_relative_polynomial : CharZero (relative_polynomial g) := algebraRat.charZero _

private instance char_zero_quotient : CharZero P.exists_factor_cyclic_quotient :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.integer_matrix_to_field h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.exists_factor_cyclic_quotient := Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inr P.root))

private theorem map_zeta : P.integer_matrix_to_field P.zeta = algebraMap ℂ (relative_polynomial g) (residue_character_component M) := by
  rw [map_away_mk, aeval_X, standard_monomial, Sum.elim_inr, P.general_position_singleton_of_pow_eq_one]

private theorem is_primitive_root_zeta_image (hM : M ≠ 0) :
    IsPrimitiveRoot (P.integer_matrix_to_field P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [map_zeta, residue_character_component]
  exact h.map_of_injective (algebraMap ℂ (relative_polynomial g)).injective

private theorem is_integral_zeta (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.integer_matrix_to_field P.integer_matrix_map_injective_1).1
    ((P.is_primitive_root_zeta_image hM).isIntegral (by positivity))

private theorem minpoly_zeta (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.integer_matrix_to_field P.integer_matrix_map_injective_1]
  exact (Polynomial.cyclotomic_eq_minpoly (P.is_primitive_root_zeta_image hM) (by positivity)).symm

private abbrev ideal_algebra : P.weighted_generator_algebra := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def exists_simple_lie_algebra_realization (hM : M ≠ 0) : PowerBasis ℤ P.weighted_generator_algebra := Algebra.adjoin.powerBasis' (P.is_integral_zeta hM)

private theorem power_basis_gen_eq (hM : M ≠ 0) : (P.exists_simple_lie_algebra_realization hM).gen = P.ideal_algebra := by
  rw [exists_simple_lie_algebra_realization, Algebra.adjoin.powerBasis'_gen]

private theorem minpoly_power_basis_gen (hM : M ≠ 0) :
    minpoly ℤ (P.exists_simple_lie_algebra_realization hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [exists_simple_lie_algebra_realization, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.minpoly_zeta hM]

private def cyclotomic_eval_hom (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.weighted_generator_algebra →ₐ[ℤ] k :=
  (P.exists_simple_lie_algebra_realization hM).lift ω (by rw [P.minpoly_power_basis_gen hM]; exact hω)

private theorem cyclotomic_eval_hom_generator (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.cyclotomic_eval_hom hM ω hω P.ideal_algebra = ω := by
  rw [← P.power_basis_gen_eq hM, cyclotomic_eval_hom, PowerBasis.lift_gen]

private theorem exists_nonzero_int_dvd (hM : M ≠ 0) {f : P.weighted_generator_algebra} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.weighted_generator_algebra) := by
  have := (P.exists_simple_lie_algebra_realization hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, form_nonneg_of_mem⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, form_nonneg_of_mem, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem padic_int_cast_ne_zero {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem is_unit_of_nat_power {k : Type} [Field k] [Algebra P.weighted_generator_algebra k] {f : P.weighted_generator_algebra} {n : ℤ}
    (pairing_neg_left : f ∣ (n : P.weighted_generator_algebra)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.weighted_generator_algebra k f) := by
  have h := map_dvd (algebraMap P.weighted_generator_algebra k) pairing_neg_left
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

private theorem ring_hom_ext_generator {S : Type*} [Ring S] {f₁ f₂ : P.weighted_generator_algebra →+* S}
    (h : f₁ P.ideal_algebra = f₂ P.ideal_algebra) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.weighted_generator_algebra r) = f₂ (algebraMap ℤ P.weighted_generator_algebra r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

private def specialized_polynomial_system (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.sta_100 k) :=
  P.valuation_approximation_of_dedekind.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section DifferentialMatrixModel

variable {k : Type} [Field k] [Algebra P.weighted_generator_algebra k]

private def weighted_quotient_hom (ω : k) : P.exists_factor_cyclic_quotient →+* MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω :=
  Ideal.Quotient.lift P.valuation_approximation_of_dedekind ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem specialization_algebra_map (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) (d : P.weighted_generator_algebra) :
    P.weighted_quotient_hom ω (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient d) = algebraMap P.weighted_generator_algebra _ d := by
  have h := P.ring_hom_ext_generator (f₁ := (P.weighted_quotient_hom ω).comp (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient))
    (f₂ := algebraMap P.weighted_generator_algebra (MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.weighted_generator_algebra k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensor_to_weighted_quotient (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient →ₐ[k] MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.weighted_quotient_hom ω with commutes' := P.specialization_algebra_map ω hω } fun _ _ => Commute.all _ _

private abbrev generator_base_change (i : P.sta_100) : k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient := (1 : k) ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X i)

private theorem evaluate_standard_monomials (G : MvPolynomial P.sta_100 ℤ) :
    aeval (P.generator_base_change (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind G := by
  set f := (aeval (P.generator_base_change (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.weighted_generator_algebra) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.valuation_approximation_of_dedekind)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem specialized_ideal_le_ker_aeval (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    P.specialized_polynomial_system k ω ≤ RingHom.ker (aeval (P.generator_base_change (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.evaluate_standard_monomials,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.evaluate_standard_monomials, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inr P.root)) = algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient P.ideal_algebra := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.weighted_generator_algebra] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def weighted_quotient_to_tensor (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω →ₐ[k] k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient :=
  Ideal.Quotient.liftₐ _ (aeval (P.generator_base_change (k := k))) fun _ hG => P.specialized_ideal_le_ker_aeval ω hω hG

private theorem weighted_quotient_map_mk (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) (F : MvPolynomial P.sta_100 k) :
    P.weighted_quotient_to_tensor ω hω (Ideal.Quotient.mk _ F) = aeval (P.generator_base_change (k := k)) F := rfl

private theorem quotient_mk_eq_scalar_mul (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) (a : k)
    (G : MvPolynomial P.sta_100 ℤ) : P.tensor_to_weighted_quotient ω hω (a ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def integer_fiber_equiv (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient ≃ₐ[k] MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω :=
  AlgEquiv.ofAlgHom (P.tensor_to_weighted_quotient ω hω) (P.weighted_quotient_to_tensor ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.quotient_mk_eq_scalar_mul ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [weighted_quotient_map_mk, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [quotient_mk_eq_scalar_mul, weighted_quotient_map_mk, P.evaluate_standard_monomials, Algebra.TensorProduct.tmul_mul_tmul])

private theorem tensor_quotient_map_mk (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) (G : MvPolynomial P.sta_100 ℤ) :
    P.integer_fiber_equiv ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [integer_fiber_equiv, quotient_mk_eq_scalar_mul]

end DifferentialMatrixModel

private theorem aeval_zero_weight_eq_component {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have mul_vec_mem_kernel : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 mul_vec_mem_kernel).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem standard_monomial_degree_bound (s : P.sta_100) : relative_degree_bound_2 (P.weighted_norm_mul_le s) (P.standard_monomial s) := by
  cases s with
  | inl a => exact relative_degree_algebra_map (theta_constant_period_degree M a)
  | inr y => exact P.generator_weight_condition y

private def standard_monomial_endomorphism (R : Type) [CommRing R] : MvPolynomial P.sta_100 R →ₐ[R] MvPolynomial P.sta_100 R :=
  aeval fun i => if P.weighted_norm_mul_le i = 0 then X i else 0

private theorem standard_monomial_mem_approximation {G : MvPolynomial P.sta_100 ℤ} (hG : G ∈ P.valuation_approximation_of_dedekind) : P.standard_monomial_endomorphism ℤ G ∈ P.valuation_approximation_of_dedekind := by
  rw [standard_monomial_endomorphism, aeval_zero_weight_eq_component, P.mem_ideal_iff_aeval_eq_zero]
  exact aeval_weighted_component_eq_zero_2 P.standard_monomial_degree_bound ((P.mem_ideal_iff_aeval_eq_zero G).1 hG) 0

private theorem standard_monomial_eq_zero {G : MvPolynomial P.sta_100 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.weighted_norm_mul_le d) : P.standard_monomial_endomorphism ℤ G = 0 := by
  classical
  rw [standard_monomial_endomorphism, aeval_zero_weight_eq_component, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem standard_monomial_map_int_cast (k : Type) [CommRing k] (G : MvPolynomial P.sta_100 ℤ) :
    P.standard_monomial_endomorphism k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.standard_monomial_endomorphism ℤ G) := by
  set f := (P.standard_monomial_endomorphism k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.standard_monomial_endomorphism ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', standard_monomial_endomorphism, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem homogeneous_class_not_dvd_int {G : MvPolynomial P.sta_100 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.weighted_norm_mul_le d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.valuation_approximation_of_dedekind G ∣ (n : P.exists_factor_cyclic_quotient) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.valuation_approximation_of_dedekind (P.standard_monomial_endomorphism ℤ).toRingHom fun _ h => P.standard_monomial_mem_approximation h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.standard_monomial_eq_zero hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem specialized_ideal_le_comap {k : Type} [Field k] (ω : k) :
    P.specialized_polynomial_system k ω ≤ (P.specialized_polynomial_system k ω).comap (P.standard_monomial_endomorphism k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.standard_monomial_map_int_cast]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.standard_monomial_mem_approximation hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.standard_monomial_endomorphism k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [standard_monomial_endomorphism, weighted_norm_mul_le, P.root_weight_eq_zero]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem exists_weighted_homogeneous_pair {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω)]
    {G₁ G₂ : MvPolynomial P.sta_100 ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.weighted_norm_mul_le d₁ ∧
      G₂.IsWeightedHomogeneous P.weighted_norm_mul_le d₂) :
    Ideal.span {Ideal.Quotient.mk (P.specialized_polynomial_system k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.specialized_polynomial_system k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.specialized_polynomial_system k ω) (P.standard_monomial_endomorphism k).toRingHom (P.specialized_ideal_le_comap ω)
  have exists_det_difference_representation : ∀ (G : MvPolynomial P.sta_100 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.weighted_norm_mul_le d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.standard_monomial_map_int_cast,
      P.standard_monomial_eq_zero hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.specialized_polynomial_system k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.specialized_polynomial_system k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact exists_det_difference_representation G₁ d₁ h₁ hG₁; exact exists_det_difference_representation G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def quotient_to_ring : P.exists_factor_cyclic_quotient →+* P.ring :=
  (P.integer_matrix_to_field : P.exists_factor_cyclic_quotient →+* relative_polynomial g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.aeval_standard_monomial_mem G

private theorem ideal_map_injective : Function.Injective P.quotient_to_ring := fun _ _ h =>
  P.integer_matrix_map_injective_1 (congrArg Subtype.val h)

theorem exists_standard_monomial_multiple {z : relative_polynomial g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.sta_100 ℤ, (n : relative_polynomial g) * z = aeval P.standard_monomial G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem exists_generic_fiber_equiv (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.weighted_generator_algebra K]
    [IsFractionRing P.weighted_generator_algebra K] :
    ∃ e : K ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient ≃+* P.ring, ∀ a : P.exists_factor_cyclic_quotient, e ((1 : K) ⊗ₜ a) = P.quotient_to_ring a := by
  let : Algebra P.exists_factor_cyclic_quotient P.ring := P.quotient_to_ring.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.exists_factor_cyclic_quotient (nonZeroDivisors P.weighted_generator_algebra)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.exists_nonzero_int_dvd hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.exists_factor_cyclic_quotient P.ring (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient d) *
          algebraMap P.exists_factor_cyclic_quotient P.ring (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.exists_standard_monomial_multiple z.2
      have h_le_3980 : (n : P.weighted_generator_algebra) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.weighted_generator_algebra), mem_nonZeroDivisors_of_ne_zero h_le_3980, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : relative_polynomial g) * P.integer_matrix_to_field (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient (n : P.weighted_generator_algebra)) =
        P.integer_matrix_to_field (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.ideal_map_injective h]⟩
  let : Algebra P.exists_factor_cyclic_quotient (K ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := IsLocalization.tensorRight K (nonZeroDivisors P.weighted_generator_algebra)
  let e := IsLocalization.algEquiv S (K ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem is_regular_pair {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hlo_136 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hlo_136).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem is_smul_regular_map_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem regular_quotient_map_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem map_span_singleton_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem regular_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem complex_tensor_is_domain (log_height_rat_cast_le_1 : field_polynomial_bound g M) [inst : Algebra P.weighted_generator_algebra ℂ] :
    IsDomain (ℂ ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := by
  have h := P.weighted_algebra_embedding log_height_rat_cast_le_1 (algebraMap P.weighted_generator_algebra ℂ)
  rwa [show (algebraMap P.weighted_generator_algebra ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem regular_polynomial_representation (hM : M ≠ 0) (h_inj_100 : dedekind_fiber.field_ideal_condition_2) (K : Type) [Field K]
    [Algebra P.weighted_generator_algebra K] [IsFractionRing P.weighted_generator_algebra K] {G₁ G₂ : MvPolynomial P.sta_100 ℤ}
    (hG₁ : G₁ ∉ P.valuation_approximation_of_dedekind)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : relative_polynomial g) = aeval P.standard_monomial G₁ → (x₂ : relative_polynomial g) = aeval P.standard_monomial G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (h_loc_21395 : G₁.IsWeightedHomogeneous P.weighted_norm_mul_le d₁) :
    ∃ f : P.weighted_generator_algebra, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.weighted_generator_algebra F],
      IsUnit (algebraMap P.weighted_generator_algebra F f) →
        IsSMulRegular (F ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) ((1 : F) ⊗ₜ[P.weighted_generator_algebra] Ideal.Quotient.mk P.valuation_approximation_of_dedekind G₁) ∧
        IsSMulRegular (F ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) ((1 : F) ⊗ₜ[P.weighted_generator_algebra] Ideal.Quotient.mk P.valuation_approximation_of_dedekind G₂) ∧
        IsSMulRegular ((F ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.weighted_generator_algebra] Ideal.Quotient.mk P.valuation_approximation_of_dedekind G₁})
          ((1 : F) ⊗ₜ[P.weighted_generator_algebra] Ideal.Quotient.mk P.valuation_approximation_of_dedekind G₂) := by
  have := (P.exists_simple_lie_algebra_realization hM).finite
  have : Algebra.FiniteType P.weighted_generator_algebra P.exists_factor_cyclic_quotient := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.weighted_generator_algebra := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.exists_generic_fiber_equiv hM K
  have hle_121 : ∀ a, E.symm (P.quotient_to_ring a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have h_loc_13664 := hreg (P.quotient_to_ring (Ideal.Quotient.mk _ G₁)) (P.quotient_to_ring (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.quotient_to_ring (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.ideal_map_injective (h.trans (map_zero _).symm)))
  have hx₂ : P.quotient_to_ring (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at h_loc_13664
    have hlo_156 : (1 : P.ring ⧸ Ideal.span {P.quotient_to_ring (Ideal.Quotient.mk _ G₁)}) = 0 :=
      h_loc_13664 (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hlo_156
    obtain ⟨v, wed_100⟩ := hlo_156
    obtain ⟨n, hn, H, hH⟩ := P.exists_standard_monomial_multiple v.2
    refine P.homogeneous_class_not_dvd_int hd₁ h_loc_21395 hn ⟨Ideal.Quotient.mk _ H, P.integer_matrix_map_injective_1 ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : relative_polynomial g) * (w : relative_polynomial g)) wed_100
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.map_away_mk H, ← hH]
    change (n : relative_polynomial g) * (P.integer_matrix_to_field (Ideal.Quotient.mk _ G₁) * v) =
      P.integer_matrix_to_field (Ideal.Quotient.mk _ G₁) * ((n : relative_polynomial g) * v)
    ring
  have r₁ := is_smul_regular_map_equiv E.symm (regular_of_ne_zero hx₁)
  have r₂ := is_smul_regular_map_equiv E.symm (regular_of_ne_zero hx₂)
  have r₃ := regular_quotient_map_equiv E.symm _ h_loc_13664
  rw [map_span_singleton_equiv, hle_121] at r₃
  rw [hle_121] at r₁ r₂ r₃
  exact h_inj_100 P.weighted_generator_algebra K P.exists_factor_cyclic_quotient _ _ r₁ r₂ r₃

end WeightedGenerators

theorem WeightedGenerators.exists_eventual_measure_bound (h_inj_100 : dedekind_fiber.field_ideal_condition_2) (log_height_rat_cast_le_1 : field_polynomial_bound g M)
    (P : WeightedGenerators g M) (s : Finset (MvPolynomial P.sta_100 ℤ)) (hs : ∀ G ∈ s, G ∉ P.valuation_approximation_of_dedekind)
    (G₁ G₂ : MvPolynomial P.sta_100 ℤ) (hG₁ : G₁ ∉ P.valuation_approximation_of_dedekind)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : relative_polynomial g) = aeval P.standard_monomial G₁ → (x₂ : relative_polynomial g) = aeval P.standard_monomial G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.weighted_norm_mul_le d₁ ∧
      G₂.IsWeightedHomogeneous P.weighted_norm_mul_le d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.sta_100 k) := P.valuation_approximation_of_dedekind.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.sta_100 k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.approximation_ideal_is_prime
  have := (P.exists_simple_lie_algebra_realization hM).finite
  have : Algebra.FiniteType P.weighted_generator_algebra P.exists_factor_cyclic_quotient := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := CoordinateRings.finite_type_geometric_fiber_criterion.{0, 0, 0, 0, 0} ℤ P.weighted_generator_algebra P.exists_factor_cyclic_quotient ℂ
    fun {_} _ => P.complex_tensor_is_domain log_height_rat_cast_le_1
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.weighted_generator_algebra k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.weighted_generator_algebra] Ideal.Quotient.mk P.valuation_approximation_of_dedekind G ∈ nonZeroDivisors (k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.valuation_approximation_of_dedekind G ∈ nonZeroDivisors P.exists_factor_cyclic_quotient :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := CoordinateRings.base_change_non_zero_divisor (A := P.weighted_generator_algebra) hnz
    obtain ⟨n, hn, pairing_neg_left⟩ := P.exists_nonzero_int_dvd hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.is_unit_of_nat_power pairing_neg_left hk)⟩
  choose! h_le_391 h_ne_zero_496 lie_matrix_subgroup using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, h_loc_21395, h_arg_6689⟩ := hpos
  obtain ⟨f, hf, finite_permutation_bound⟩ := P.regular_polynomial_representation hM h_inj_100 (FractionRing P.weighted_generator_algebra) hG₁ hreg hd₁ h_loc_21395
  obtain ⟨exists_extension_matrix_data, exists_bounded_lattice_generators_1, h_arg_3238⟩ := P.exists_nonzero_int_dvd hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (h_le_391 G).natAbs) * exists_extension_matrix_data.natAbs, ?_, fun p hp h_loc_6042 => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, exists_bounded_lattice_generators_1, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => h_ne_zero_496 G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => h_loc_6042 (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => h_loc_6042 (((h.mul_left _).mul_right _).mul_right _)
  have h_loc_3522 : ∀ G ∈ s, ¬p ∣ (h_le_391 G).natAbs := fun G hG h =>
    h_loc_6042 (((h.trans (Finset.dvd_prod_of_mem (fun G => (h_le_391 G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ exists_extension_matrix_data.natAbs := fun h => h_loc_6042 (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.weighted_generator_algebra k := (P.cyclotomic_eval_hom hM ω hω).toRingHom.toAlgebra
  have h_loc_6329 : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω := P.cyclotomic_eval_hom_generator hM ω hω
  let e := (P.integer_fiber_equiv ω h_loc_6329).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.tensor_quotient_map_mk ω h_loc_6329
  have hT : IsDomain (k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact WeightedGenerators.padic_int_cast_ne_zero hpa)
  have : Nontrivial (k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.sta_100 k ⧸ P.specialized_polynomial_system k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.specialized_polynomial_system k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (lie_matrix_subgroup G hG k (WeightedGenerators.padic_int_cast_ne_zero (h_loc_3522 G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := finite_permutation_bound k (P.is_unit_of_nat_power h_arg_3238 (WeightedGenerators.padic_int_cast_ne_zero hpf))
    refine is_regular_pair ?_ ?_ (P.exists_weighted_homogeneous_pair ω ⟨d₁, d₂, hd₁, hd₂, h_loc_21395, h_arg_6689⟩)
    · rw [← he]
      exact is_smul_regular_map_equiv e s₁
    · have h := regular_quotient_map_equiv e _ s₃
      rwa [map_span_singleton_equiv, he, he] at h

end w_arith.AbelianHeights_1
