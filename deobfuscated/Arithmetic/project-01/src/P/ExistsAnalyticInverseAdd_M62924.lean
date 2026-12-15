module
public import P.ExistsSectionDerivativeMatrix_M69096

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1

section Scheme
variable {X : Scheme.{0}} [IsIntegral X]

noncomputable def localRing_1 (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem exists_local_fraction_representation {x : X} {f : X.functionField} : f ∈ localRing_1 x ↔ formal_series_relation x f := Iff.rfl

theorem stalk_to_function_field_injective (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem formal_relation_generic_point (f : X.functionField) : formal_series_relation (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem generic_point_mem_open_of_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩

theorem exists_generic_open_formal_series_relation {x : X} {f : X.functionField} (hf : formal_series_relation x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, formal_series_relation y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩

omit [IsIntegral X] in
theorem from_spec_mem_affine_open {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem local_relation_iff_clear_denominator {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : formal_series_relation (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := from_spec_mem_affine_open hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

theorem mem_germ_range_iff {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, formal_series_relation x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra eva_108
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I eva_108
      obtain ⟨s, hs, hsy⟩ := (local_relation_iff_clear_denominator hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (from_spec_mem_affine_open hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

end Scheme

namespace ProperIntegralVariety
variable {k : Type} [Field k] {V : ProperIntegralVariety k} {x : V.X} {f g : V.K}

theorem formal_relation_constant (x : V.X) (c : k) : formal_series_relation x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩

theorem formal_relation_of_mem_adjoin {s : Set V.K} (hs : ∀ y ∈ s, formal_series_relation x y) (hf : f ∈ Algebra.adjoin k s) :
    formal_series_relation x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact formal_relation_constant x c
  | add _ _ _ _ ha hb => exact (localRing_1 x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (localRing_1 x).mul_mem ha hb

theorem unit_at_iff_stalk_unit {a : V.X.presheaf.stalk x} : is_unit_at x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (stalk_to_function_field_injective x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩

theorem is_unit_at.mul (hf : is_unit_at x f) (hg : is_unit_at x g) : is_unit_at x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (localRing_1 x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (localRing_1 x).mul_mem hf.2.2 hg.2.2⟩

theorem is_unit_at.exi_104 (hf : is_unit_at x f) : is_unit_at x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩

theorem CartierDivisor.cartier_eqn_ne_zero (D : V.CartierDivisor) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])

namespace FieldValuedPoint
variable {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F)

theorem homogeneous_coeff_scalar_tower (a : V.X.presheaf.stalk P.pt) : P.value_1 (algebraMap _ V.K a) = P.eval a :=
  (stalk_to_function_field_injective P.pt).extend_apply _ _ a

theorem stalk_closed_point_to_apply (c : k) : P.value_1 (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := formal_relation_constant P.pt c
  rw [← ha, homogeneous_coeff_scalar_tower, P.eval_const c a ha]

theorem value_derivation_add (hf : formal_series_relation P.pt f) (hg : formal_series_relation P.pt g) : P.value_1 (f + g) = P.value_1 f + P.value_1 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, homogeneous_coeff_scalar_tower, homogeneous_coeff_scalar_tower, homogeneous_coeff_scalar_tower, map_add]

theorem theta_eq_base_mul_eval (hf : formal_series_relation P.pt f) (hg : formal_series_relation P.pt g) : P.value_1 (f * g) = P.value_1 f * P.value_1 g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, homogeneous_coeff_scalar_tower, homogeneous_coeff_scalar_tower, homogeneous_coeff_scalar_tower, map_mul]

theorem value_ne_zero_iff_is_unit_at_1 : P.value_1 f ≠ 0 ↔ is_unit_at P.pt f := by
  by_cases hf : formal_series_relation P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [homogeneous_coeff_scalar_tower, unit_at_iff_stalk_unit, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩

theorem value_inv_of_ne_zero (hf : is_unit_at P.pt f) : P.value_1 f⁻¹ = (P.value_1 f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.theta_eq_base_mul_eval hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), stalk_closed_point_to_apply, map_one]
end FieldValuedPoint
end ProperIntegralVariety

theorem rationals_and_tuple_mem_valuation_subring.mem_of_mem_adjoin {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : rationals_and_tuple_mem_valuation_subring O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb

end w_arith.MonotoneChainCompleteness
