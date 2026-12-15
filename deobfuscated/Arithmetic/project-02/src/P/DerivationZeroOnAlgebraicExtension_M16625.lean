import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial
open scoped TensorProduct

namespace IntegralElements_2

private theorem derivation_zero_on_algebraic_extension {K E M : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Algebra.IsAlgebraic K E] [AddCommGroup M] [Module E M]
    (d : Derivation ℤ E M) (h : ∀ c : K, d (algebraMap K E c) = 0) (f : E) : d f = 0 := by
  have hP : ∀ p : K[X], d (aeval f p) = aeval f (derivative p) • d f := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp [h]
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n c _ =>
      simp only [map_mul, map_pow, aeval_C, aeval_X, Derivation.leibniz, h, smul_zero, add_zero,
        Derivation.leibniz_pow, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
        map_natCast, Nat.add_sub_cancel, zero_add]
      rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hint : IsIntegral K f := (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
  have hsep : (minpoly K f).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have h0 := hP (minpoly K f)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K f))

private theorem base_change_of_tensor_injective {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))) {x : F} (hx : Transcendental k x) :
    Transcendental k' (algebraMap F F' x) := by
  rw [transcendental_iff_injective] at hx ⊢
  let g : k[X] →ₗ[k] F := (aeval x).toLinearMap
  let Φ : k'[X] → F' := fun p => Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F') (LinearMap.lTensor k' g (polyEquivTensor k k' p))
  have hΦ : Function.Injective Φ :=
    hinj.comp ((Module.Flat.lTensor_preserves_injective_linearMap g hx).comp
      (polyEquivTensor k k').injective)
  have heq : ∀ p, Φ p = aeval (algebraMap F F' x) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Φ, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n c =>
      simp [Φ, g, aeval_monomial]
  intro p q hpq
  exact hΦ (by rw [heq, heq]; exact hpq)

private theorem exists_derivation_extension_of_formally_etale (hAlg : intermediate_polynomial_condition_1) (h_arg_12723 : subfield_polynomial_condition_2)
    {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IsCurveFunctionField k F) (hF' : IsCurveFunctionField k' F') (ring_hom_ext_of_surjective_mod : field_base_change_condition_1 k F k' F')
    (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k)
    (hab : ∀ c : k, a (algebraMap k F c) = algebraMap k F (b c))
    (h_le_2999 : ∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) :
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
  obtain ⟨x, hx, hfin⟩ := hF.group_scheme_of_fiber_conditions
  have : CharZero k := hF.field_identity_eq
  have : CharZero k' := hF'.field_identity_eq
  set K0 := IntermediateField.adjoin k {x} with hK0
  have : Algebra.IsAlgebraic K0 F := Algebra.IsAlgebraic.of_finite K0 F
  set x' := algebraMap F F' x with hx'
  have h_loc_16938 : Transcendental k' x' := base_change_of_tensor_injective ring_hom_ext_of_surjective_mod.2 hx
  set h_loc_19327 := IntermediateField.adjoin k' {x'} with h_lt_325
  have hmem : x' ∈ h_loc_19327 := IntermediateField.mem_adjoin_simple_self k' x'
  set first_variable_not_mem_ideal : h_loc_19327 := ⟨x', hmem⟩ with h_arg_14796
  have h_loc_24386 : Transcendental k' first_variable_not_mem_ideal := fun h => h_loc_16938 (h.algHom h_loc_19327.val)
  have htop : IntermediateField.adjoin k' {first_variable_not_mem_ideal} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : F') ∈ (IntermediateField.adjoin k' {first_variable_not_mem_ideal}).map h_loc_19327.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    exact this ▸ hz
  have : CharZero h_loc_19327 := charZero_of_injective_algebraMap (algebraMap k' h_loc_19327).injective
  have h_mem_580 : ∀ c ∈ K0, algebraMap F F' c ∈ h_loc_19327 := by
    intro c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      exact hmem
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F']
      exact h_loc_19327.algebraMap_mem _
    | add c e _ _ hc he => rw [map_add]; exact add_mem hc he
    | inv c _ hc => rw [map_inv₀]; exact inv_mem hc
    | mul c e _ _ hc he => rw [map_mul]; exact mul_mem hc he
  have halg : ∀ f : F, IsAlgebraic h_loc_19327 (algebraMap F F' f) := by
    intro f
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) f
    let φ : K0 →+* h_loc_19327 := ((algebraMap F F').comp (algebraMap K0 F)).codRestrict h_loc_19327
      (fun c => h_mem_580 c c.2)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    have hcomp : (algebraMap h_loc_19327 F').comp φ = (algebraMap F F').comp (algebraMap K0 F) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, hpf, map_zero]
  have : Algebra.IsAlgebraic h_loc_19327 F' := by
    have hle : IntermediateField.adjoin k' (Set.range (algebraMap F F')) ≤
        (algebraicClosure h_loc_19327 F').restrictScalars k' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      exact mem_algebraicClosure_iff.mpr (halg f)
    refine ⟨fun z => ?_⟩
    have hz : z ∈ (algebraicClosure h_loc_19327 F').restrictScalars k' := hle (ring_hom_ext_of_surjective_mod.1 ▸ trivial)
    exact mem_algebraicClosure_iff.mp hz
  obtain ⟨A1, h_arg_11037, h_arg_11996⟩ := h_arg_12723 k' h_loc_19327 first_variable_not_mem_ideal h_loc_24386 htop a' 0
  obtain ⟨h_loc_13431, h_arg_11225, h_arg_8167⟩ := h_arg_12723 k' h_loc_19327 first_variable_not_mem_ideal h_loc_24386 htop 0 1
  obtain ⟨A2, hA2, -⟩ := hAlg h_loc_19327 F' A1
  obtain ⟨h_loc_16127, h_le_3804, -⟩ := hAlg h_loc_19327 F' h_loc_13431
  set A := A2 + algebraMap F F' (a x) • h_loc_16127 with hA
  have h_loc_5677 : ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k' h_loc_19327 F', hA, Derivation.add_apply, Derivation.smul_apply,
      hA2, h_le_3804, h_arg_11037, h_arg_11225, Derivation.zero_apply, map_zero, map_zero, smul_zero, add_zero,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨A, ?_, h_loc_5677⟩
  set d : Derivation ℤ F F' := A.compAlgebraMap F - (Algebra.linearMap F F').compDer a with hd
  have h_le_969 : ∀ c : K0, d (algebraMap K0 F c) = 0 := by
    rintro ⟨c, hc⟩
    show d c = 0
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      have h1 : A x' = algebraMap F F' (a x) := by
        have hx0 : x' = algebraMap h_loc_19327 F' first_variable_not_mem_ideal := rfl
        rw [hx0, hA, Derivation.add_apply, Derivation.smul_apply, hA2, h_le_3804, h_arg_11996, h_arg_8167, map_zero,
          map_one, zero_add, smul_eq_mul, mul_one]
      have h2 : A (algebraMap F F' x) = algebraMap F F' (a x) := h1
      simp [hd, Derivation.compAlgebraMap, h2]
    | algebraMap r =>
      have h1 : A (algebraMap F F' (algebraMap k F r)) = algebraMap F F' (a (algebraMap k F r)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F', h_loc_5677, h_le_2999,
          hab, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      simp [hd, Derivation.compAlgebraMap, h1]
    | add c e _ _ hc he => rw [map_add, hc, he, add_zero]
    | inv c _ hc => rw [Derivation.leibniz_inv, hc, smul_zero]
    | mul c e _ _ hc he => rw [Derivation.leibniz, hc, he, smul_zero, smul_zero, add_zero]
  intro f
  have := derivation_zero_on_algebraic_extension d h_le_969 f
  simpa [hd, Derivation.compAlgebraMap, sub_eq_zero] using this

end IntegralElements_2

theorem intermediate_valuation_extension_3 : valuation_restriction_condition_16 := by
  intro hAlg h_arg_12723 k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' ring_hom_ext_of_surjective_mod
  have h2 := fun a a' b hab h_le_2999 =>
    IntegralElements_2.exists_derivation_extension_of_formally_etale hAlg h_arg_12723 hF hF' ring_hom_ext_of_surjective_mod a a' b hab h_le_2999
  refine ⟨fun D => ?_, h2⟩
  obtain ⟨A, hAF, h_loc_2316⟩ := h2 (D.restrictScalars ℤ) 0 0 (by simp) (by simp)
  have h_ne_zero_861 : ∀ c : k', A (algebraMap k' F' c) = 0 := fun c => by simp [h_loc_2316 c]
  refine ⟨Derivation.mk' ⟨⟨A, A.map_add⟩, fun c z => ?_⟩ (fun u v => A.leibniz u v), ?_⟩
  · simp [Algebra.smul_def, Derivation.leibniz, h_ne_zero_861]
  · intro f
    exact hAF f

end w_arith.IntermediateFieldIndependence_2
