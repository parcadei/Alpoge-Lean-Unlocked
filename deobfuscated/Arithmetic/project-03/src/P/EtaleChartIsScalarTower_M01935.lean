module
public import P.ProjectiveImageCriterion_M90199

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1

variable {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace IntegralSpecialization

def generator_at (w : ι → E.K) (l : ι) : gen w := ⟨w l, IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)⟩

theorem coe_aeval_generated_field (p : MvPolynomial ι ℤ) : ((aeval (generator_at w) p : gen w) : E.K) = aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, generator_at]

end IntegralSpecialization

open IntegralSpecialization

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion g w)

def multiindex_weight : Fin M.dim → E.K := fun k => aeval w (M.base k)

def exists_uniform_pairing_constants : Fin M.dim → gen w := fun k => aeval (generator_at w) (M.base k)

def distinguished_field_element : E.K := aeval w M.prim

def distinguished_generator : gen w := aeval (generator_at w) M.prim

theorem coe_multiindex_weight (k : Fin M.dim) : (M.exists_uniform_pairing_constants k : E.K) = M.multiindex_weight k := coe_aeval_generated_field _

theorem integral_element_coercion : (M.distinguished_generator : E.K) = M.distinguished_field_element := coe_aeval_generated_field _

def canonical_indexed_field : FinitelyIndexedField where
  K := E.K
  τ := Fin M.dim
  y := M.multiindex_weight
  indep := M.indep

@[reducible] def polynomial_algebra_structure : Algebra (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (aeval M.exists_uniform_pairing_constants).toRingHom.toAlgebra

attribute [local instance] polynomial_algebra_structure

theorem coe_algebra_map_eq_aeval (a : MvPolynomial (Fin M.dim) ℚ) :
    ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) a : gen w) : E.K) = aeval M.multiindex_weight a := by
  show (gen w).val (aeval M.exists_uniform_pairing_constants a) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f a) (funext fun k => M.coe_multiindex_weight k)

theorem polynomial_algebra_map_injective : Function.Injective (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)) := by
  intro a b h
  apply M.indep
  have := congrArg (fun x : gen w => (x : E.K)) h
  simp only [coe_algebra_map_eq_aeval] at this
  exact this

instance faithful_smul_generic_module : FaithfulSMul (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr M.polynomial_algebra_map_injective

@[reducible] def rational_function_algebra_structure : Algebra (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] rational_function_algebra_structure

instance etale_chart_is_scalar_tower : IsScalarTower (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (gen w) := FractionRing.isScalarTower_liftAlgebra _ _

theorem polynomial_evaluation_identity_1 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    q.eval₂ (aeval (R := ℤ) M.base).toRingHom u ∈ witt_constraint_polynomials w ↔
      q.eval₂ (aeval (R := ℤ) M.multiindex_weight).toRingHom (aeval w u) = 0 := by
  rw [witt_constraint_polynomials, RingHom.mem_ker]
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.multiindex_weight).toRingHom := RingHom.ext fun p => by
    show aeval w (aeval M.base p) = aeval M.multiindex_weight p
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact Iff.of_eq (congrArg (· = 0) h2)

def rat_func_equiv_of_generator : MvPolynomial (Fin M.dim) ℚ ≃ₐ[ℚ] rat_adjoin_range M.multiindex_weight := M.indep.aevalEquiv

theorem coe_polynomial_eq_aeval (a : MvPolynomial (Fin M.dim) ℚ) : (M.rat_func_equiv_of_generator a : E.K) = aeval M.multiindex_weight a :=
  M.indep.algebraMap_aevalEquiv a

theorem span_image_description {m : ℕ} (z : Fin m → gen w) :
    (Submodule.span (rat_adjoin_range M.multiindex_weight) (Set.range fun i => (z i : E.K)) : Set E.K) =
      Subtype.val '' (Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) : Set (gen w)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun i => M.rat_func_equiv_of_generator.symm (c i), rfl⟩, ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, coe_algebra_map_eq_aeval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coe_polynomial_eq_aeval, AlgEquiv.apply_symm_apply]
    rfl
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => M.rat_func_equiv_of_generator (c i), ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, coe_algebra_map_eq_aeval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coe_polynomial_eq_aeval]
    rfl

theorem root_relation_subgroup_image {J : Set (gen w)} {d : gen w} (hd : d ∈ J) (hd₀ : d ≠ 0) :
    root_relation_subgroup (Subtype.val '' J) = Subtype.val '' root_relation_subgroup J := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hdu⟩ := hy (d : E.K) ⟨d, hd, rfl⟩
    have hd' : (d : E.K) ≠ 0 := fun h => hd₀ (Subtype.val_injective (by simpa using h))
    have h_loc_99 : y = ((u / d : gen w) : E.K) := by
      rw [IntermediateField.coe_div, hdu, mul_div_cancel_right₀ _ hd']
    refine ⟨u / d, fun x hx => ?_, h_loc_99.symm⟩
    obtain ⟨v, wed_100, hvx⟩ := hy (x : E.K) ⟨x, hx, rfl⟩
    have : v = u / d * x := Subtype.val_injective (by rw [hvx, IntermediateField.coe_mul, ← h_loc_99])
    exact this ▸ wed_100
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨y * x, hy x hx, rfl⟩

theorem exists_power_aeval (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w))
    (D : MvPolynomial (Fin M.dim) ℤ) (hD : D ≠ 0) :
    root_relation_subgroup {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.multiindex_weight D * y} =
    Subtype.val '' root_relation_subgroup (denominator_submodule O (map (algebraMap ℤ ℚ) D)) := by
  have aeval_smul_of_homogeneous_2 : ∀ y : gen w, ((map (algebraMap ℤ ℚ) D • y : gen w) : E.K) = aeval (R := ℤ) M.multiindex_weight D * y := fun y => by
    rw [Algebra.smul_def, IntermediateField.coe_mul, coe_algebra_map_eq_aeval, aeval_map_algebraMap]
  have blo_104 : {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.multiindex_weight D * y} =
      Subtype.val '' denominator_submodule O (map (algebraMap ℤ ℚ) D) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n, _, ⟨y, hy, rfl⟩, h⟩
      exact ⟨x, ⟨hx, n, y, hy, Subtype.val_injective (by rw [IntermediateField.coe_pow, aeval_smul_of_homogeneous_2]; exact h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, n, y, hy, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, n, y, ⟨y, hy, rfl⟩, by rw [← IntermediateField.coe_pow, h, aeval_smul_of_homogeneous_2]⟩
  rw [blo_104]
  refine root_relation_subgroup_image (d := map (algebraMap ℤ ℚ) D • 1) ⟨?_, 1, 1, O.one_mem, by rw [pow_one]⟩ ?_
  · exact Subalgebra.smul_mem _ O.one_mem _
  · intro h
    have := congrArg (fun x : gen w => (x : E.K)) h
    simp only [aeval_smul_of_homogeneous_2, IntermediateField.coe_one, mul_one, IntermediateField.coe_zero] at this
    exact hD (by
      have h0 : aeval M.multiindex_weight (map (algebraMap ℤ ℚ) D) = aeval M.multiindex_weight (0 : MvPolynomial (Fin M.dim) ℚ) := by
        rw [aeval_map_algebraMap, this, map_zero]
      exact (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int) (by simpa using M.indep h0))

theorem integral_over_weight_adjoin {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    IsIntegral (rat_adjoin_range M.multiindex_weight) (x : E.K) := by
  refine IsIntegral.map_of_comp_eq M.rat_func_equiv_of_generator.toRingHom (gen w).val.toRingHom (RingHom.ext fun a => ?_) hx
  show ((M.rat_func_equiv_of_generator a : rat_adjoin_range M.multiindex_weight) : E.K) = ((algebraMap _ (gen w) a : gen w) : E.K)
  rw [coe_polynomial_eq_aeval, coe_algebra_map_eq_aeval]

theorem integral_of_multiindex_weight {x : gen w} (hx : IsIntegral (rat_adjoin_range M.multiindex_weight) (x : E.K)) :
    IsIntegral (MvPolynomial (Fin M.dim) ℚ) x := by
  obtain ⟨p, hp, exi_115⟩ := hx
  refine ⟨p.map M.rat_func_equiv_of_generator.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    M.rat_func_equiv_of_generator.symm.toRingHom) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      M.rat_func_equiv_of_generator.symm.toRingHom) = algebraMap (rat_adjoin_range M.multiindex_weight) E.K := RingHom.ext fun c => by
    show ((algebraMap _ (gen w) (M.rat_func_equiv_of_generator.symm c) : gen w) : E.K) = (c : E.K)
    rw [coe_algebra_map_eq_aeval, ← coe_polynomial_eq_aeval, AlgEquiv.apply_symm_apply]
  rw [hc] at h
  exact h.trans exi_115

end ProjectiveImageCriterion
end w_arith.number_field_absolute_value_condition_33
