import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace invariant_set_family_2
open Polynomial IntermediateField

theorem not_square_of_squarefree {k : Type} [Field k] [IsAlgClosed k] (f : k[X]) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∀ b : RatFunc k, b ^ 2 ≠ algebraMap k[X] (RatFunc k) f := by
  intro b hb
  have eq_zero_of_rat_mul_integral : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree eq_zero_of_rat_mul_integral]; exact_mod_cast hd.ne')
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos eq_zero_of_rat_mul_integral).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra h
      have h2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff eq_zero_of_rat_mul_integral).1 (by omega)
      exact not_isUnit_X_sub_C a (hf (X - C a) (by rwa [← pow_two]))
    omega
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := IsFractionRing.injective _ _
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap k[X] (RatFunc k) b.denom ≠ 0 := by
    intro h; exact hq (hinj (by rw [h, map_zero]))
  have key : b.num ^ 2 = f * b.denom ^ 2 := by
    apply hinj
    rw [← b.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hq')] at hb
    simp only [map_pow, map_mul]
    exact hb
  have hp : b.num ≠ 0 := by
    intro h0
    rw [h0] at key
    have : f * b.denom ^ 2 = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact eq_zero_of_rat_mul_integral h
    · exact hq (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e1 : rootMultiplicity a (b.num ^ 2) = 2 * rootMultiplicity a b.num := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  have e2 : rootMultiplicity a (f * b.denom ^ 2) = 1 + 2 * rootMultiplicity a b.denom := by
    rw [rootMultiplicity_mul (mul_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero 2 hq)), h1, pow_two,
      rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have spe_100 := congrArg (rootMultiplicity a) key
  omega

def map_pow_and_aeval_of_map_mul_right {k : Type} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)

section Field
variable {k : Type} [Field k] (f : k[X]) [Fact (Irreducible (map_pow_and_aeval_of_map_mul_right f))]

def hom_200 : AdjoinRoot (map_pow_and_aeval_of_map_mul_right f) := algebraMap (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f)) RatFunc.X

theorem adjoin_root_polynomial_map (p : k[X]) :
    aeval (hom_200 f) p =
      algebraMap (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f)) (algebraMap k[X] (RatFunc k) p) := by
  rw [hom_200, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem tensor_map_of_pure_tensor_formula (E : IntermediateField k (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f))) (ht : hom_200 f ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f)) r ∈ E := by
  have hp : ∀ p : k[X], aeval (hom_200 f) p ∈ E := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  rw [← r.num_div_denom, map_div₀, ← adjoin_root_polynomial_map, ← adjoin_root_polynomial_map]
  exact div_mem (hp _) (hp _)

theorem finrank_quadratic_adjoin_root : Module.finrank (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f)) = 2 := by
  have h0 : map_pow_and_aeval_of_map_mul_right f ≠ 0 := (Fact.out : Irreducible (map_pow_and_aeval_of_map_mul_right f)).ne_zero
  rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim, map_pow_and_aeval_of_map_mul_right, natDegree_X_pow_sub_C]

theorem finrank_adjoin_equiv :
    Module.finrank k⟮hom_200 f⟯ (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f)) = 2 := by
  let φ : RatFunc k →+* k⟮hom_200 f⟯ :=
    (algebraMap (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f))).codRestrict k⟮hom_200 f⟯
      (tensor_map_of_pure_tensor_formula f _ (mem_adjoin_simple_self k _))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f))).injective
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    let ψ := IsScalarTower.toAlgHom k (RatFunc k) (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f))
    have hle : k⟮hom_200 f⟯ ≤ ψ.fieldRange :=
      adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, rfl⟩)
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle hx)
    exact ⟨r, Subtype.ext hr⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ hbij)
    (RingEquiv.refl (AdjoinRoot (map_pow_and_aeval_of_map_mul_right f))) (by ext r; rfl)]
  exact finrank_quadratic_adjoin_root f

theorem adjoin_top_of_base_extension : k⟮hom_200 f, AdjoinRoot.root (map_pow_and_aeval_of_map_mul_right f)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : hom_200 f ∈ k⟮hom_200 f, AdjoinRoot.root (map_pow_and_aeval_of_map_mul_right f)⟯ := subset_adjoin k _ (by simp)
  have hy : AdjoinRoot.root (map_pow_and_aeval_of_map_mul_right f) ∈ k⟮hom_200 f, AdjoinRoot.root (map_pow_and_aeval_of_map_mul_right f)⟯ :=
    subset_adjoin k _ (by simp)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (tensor_map_of_pure_tensor_formula f _ ht _) (pow_mem hy i)

theorem adjoin_root_sq_eq_add_one : AdjoinRoot.root (map_pow_and_aeval_of_map_mul_right f) ^ 2 = aeval (hom_200 f) f := by
  have h : eval₂ (AdjoinRoot.of (map_pow_and_aeval_of_map_mul_right f)) (AdjoinRoot.root (map_pow_and_aeval_of_map_mul_right f))
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) = 0 := AdjoinRoot.eval₂_root (map_pow_and_aeval_of_map_mul_right f)
  rw [adjoin_root_polynomial_map]
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

end Field

end invariant_set_family_2

theorem invariant_set_family_2 : SeparatingFormFamily := by
  intro k _ _ _ f hf hd
  have hirr : Irreducible (invariant_set_family_2.map_pow_and_aeval_of_map_mul_right f) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (invariant_set_family_2.not_square_of_squarefree f hf hd)
  have : Fact (Irreducible (invariant_set_family_2.map_pow_and_aeval_of_map_mul_right f)) := ⟨hirr⟩
  have trace_bound_of_entry_bounds : Transcendental k (invariant_set_family_2.hom_200 f) :=
    (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (AdjoinRoot (invariant_set_family_2.map_pow_and_aeval_of_map_mul_right f))).injective).2
      RatFunc.transcendental_X
  have hfin := invariant_set_family_2.finrank_adjoin_equiv f
  refine ⟨AdjoinRoot (invariant_set_family_2.map_pow_and_aeval_of_map_mul_right f), inferInstance, inferInstance, invariant_set_family_2.hom_200 f,
    AdjoinRoot.root _, ⟨⟨invariant_set_family_2.hom_200 f, trace_bound_of_entry_bounds,
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)⟩, ?_⟩,
    trace_bound_of_entry_bounds, invariant_set_family_2.adjoin_top_of_base_extension f, invariant_set_family_2.adjoin_root_sq_eq_add_one f, hfin⟩
  intro x hx
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exact ⟨c, hc⟩

end w_arith.PlaneOctic_1
