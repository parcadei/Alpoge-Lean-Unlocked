module
public import P.Sized_M75717
public import P.InjectivePolynomialEmbedding_M11551

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.WeightedGenerators

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : WeightedGenerators g M)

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

section DifferentialMatrixModel

variable {k : Type} [Field k] [Algebra P.weighted_generator_algebra k]

private def weighted_quotient_hom (ω : k) : P.exists_factor_cyclic_quotient →+* MvPolynomial P.sta_100 k ⧸ PolynomialRelations_11.weighted_relation_ideal P k ω :=
  Ideal.Quotient.lift P.valuation_approximation_of_dedekind ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem specialization_algebra_map (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) (d : P.weighted_generator_algebra) :
    P.weighted_quotient_hom ω (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient d) = algebraMap P.weighted_generator_algebra _ d := by
  have h := P.ring_hom_ext_generator (f₁ := (P.weighted_quotient_hom ω).comp (algebraMap P.weighted_generator_algebra P.exists_factor_cyclic_quotient))
    (f₂ := algebraMap P.weighted_generator_algebra (MvPolynomial P.sta_100 k ⧸ PolynomialRelations_11.weighted_relation_ideal P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.weighted_generator_algebra k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensor_to_weighted_quotient (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient →ₐ[k] MvPolynomial P.sta_100 k ⧸ PolynomialRelations_11.weighted_relation_ideal P k ω :=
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

private theorem weighted_ideal_le_eval_ker (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    PolynomialRelations_11.weighted_relation_ideal P k ω ≤ RingHom.ker (aeval (P.generator_base_change (k := k))) := by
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
    MvPolynomial P.sta_100 k ⧸ PolynomialRelations_11.weighted_relation_ideal P k ω →ₐ[k] k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient :=
  Ideal.Quotient.liftₐ _ (aeval (P.generator_base_change (k := k))) fun _ hG => P.weighted_ideal_le_eval_ker ω hω hG

private theorem weighted_quotient_map_mk (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω)
    (F : MvPolynomial P.sta_100 k) :
    P.weighted_quotient_to_tensor ω hω (Ideal.Quotient.mk _ F) = aeval (P.generator_base_change (k := k)) F := rfl

private theorem quotient_mk_eq_scalar_mul (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) (a : k)
    (G : MvPolynomial P.sta_100 ℤ) : P.tensor_to_weighted_quotient ω hω (a ⊗ₜ Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def integer_fiber_equiv (ω : k) (hω : algebraMap P.weighted_generator_algebra k P.ideal_algebra = ω) :
    k ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient ≃ₐ[k] MvPolynomial P.sta_100 k ⧸ PolynomialRelations_11.weighted_relation_ideal P k ω :=
  AlgEquiv.ofAlgHom (P.tensor_to_weighted_quotient ω hω) (P.weighted_quotient_to_tensor ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.quotient_mk_eq_scalar_mul ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [weighted_quotient_map_mk, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [quotient_mk_eq_scalar_mul, weighted_quotient_map_mk, P.evaluate_standard_monomials, Algebra.TensorProduct.tmul_mul_tmul])

end DifferentialMatrixModel

end w_arith.AbelianHeights_1.WeightedGenerators

namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem weighted_relation_ideal_is_prime (hlo_168 : polynomial_level_condition g M) (P : WeightedGenerators g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (weighted_relation_ideal P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := hlo_168.2.1.ne'
  have log_height_rat_cast_le_1 : field_polynomial_bound g M := hlo_168.2.2.2.2.2.2.1
  let : Algebra P.weighted_generator_algebra ℂ := (P.cyclotomic_eval_hom hM ω hω).toRingHom.toAlgebra
  have h_loc_6329 : algebraMap P.weighted_generator_algebra ℂ P.ideal_algebra = ω := P.cyclotomic_eval_hom_generator hM ω hω
  have hT : IsDomain (ℂ ⊗[P.weighted_generator_algebra] P.exists_factor_cyclic_quotient) := P.weighted_algebra_embedding log_height_rat_cast_le_1 (algebraMap P.weighted_generator_algebra ℂ)
  have : IsDomain (MvPolynomial P.sta_100 ℂ ⧸ weighted_relation_ideal P ℂ ω) :=
    MulEquiv.isDomain _ (P.integer_fiber_equiv ω h_loc_6329).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem standard_monomial_evaluation_compatibility {P : WeightedGenerators g M} {σ₀ : Der_100 g 2 → Der_100 g M}
    {n₂ : (Der_100 g 2 → Der_100 g M) → ℤ} (h_loc_7251 : ConjugateTorusForms P σ₀ n₂) (G₁ G₂ : MvPolynomial P.sta_100 ℤ)
    (h₁ : aeval P.standard_monomial G₁ = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1)
    (h₂ : aeval P.standard_monomial G₂ = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂)) :
    ∀ x ∈ rat_adjoin_range fun l => period_fraction_map g (P.standard_monomial l),
      aeval (fun l => period_fraction_map g (P.standard_monomial l)) G₂ * x / aeval (fun l => period_fraction_map g (P.standard_monomial l)) G₁ ∈
        rat_adjoin_range (fun l => period_fraction_map g (P.standard_monomial l)) →
      x / aeval (fun l => period_fraction_map g (P.standard_monomial l)) G₁ ∈ rat_adjoin_range fun l => period_fraction_map g (P.standard_monomial l) := by
  let φ : relative_polynomial g →+* period_scalar_algebra g := period_fraction_map g
  let f : relative_polynomial g →ₐ[ℚ] period_scalar_algebra g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have com_102 : ∀ G : MvPolynomial P.sta_100 ℤ,
      aeval (fun l => period_fraction_map g (P.standard_monomial l)) G = f (aeval P.standard_monomial G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have h_loc_16034 : rat_adjoin_range (fun l => period_fraction_map g (P.standard_monomial l)) = P.ring.map f := by
    rw [WeightedGenerators.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := h_loc_7251
  intro x hx height_ratio_le
  rw [com_102, com_102] at height_ratio_le
  rw [com_102]
  rw [h_loc_16034] at hx height_ratio_le ⊢
  by_cases h0 : f (aeval P.standard_monomial G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 height_ratio_le
  have hab : aeval P.standard_monomial G₂ * a = aeval P.standard_monomial G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.aeval_standard_monomial_mem G₁⟩
  let x₂ : P.ring := ⟨_, P.aeval_standard_monomial_mem G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.standard_monomial G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
