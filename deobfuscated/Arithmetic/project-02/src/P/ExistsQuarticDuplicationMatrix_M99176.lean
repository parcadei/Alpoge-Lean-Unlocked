import P.BoundedLatticePairsOfMem_M14448
import P.ExistsPrimeLeOfDerivativeDetNotMem_M55627
import P.ExistsColumnChoiceForDetProduct_M45049
import P.PrimeSpecializationOfUniformizer_M39803

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal TensorProduct

namespace number_field_valuation_condition_holds_19

theorem weighted_bounds_mul {K : Type} [Field K] {V : ValuationSubring K} {x y : K} (hx : x ∈ V) (hy : y ∈ V.nonunits) :
    x * y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (V.mem_nonunits_iff.1 hy) ((V.valuation_le_one_iff _).2 hx)

theorem exists_quartic_duplication_matrix {F K T : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} [IsDiscreteValuationRing O]
    [CommRing T] [IsNoetherianRing T] [Algebra O T] (f : T →ₐ[O] K) (hf : Function.Injective f) {π : O}
    (hπ : Irreducible π) (hr : (Ideal.span {algebraMap O T π}).IsRadical) {d : Derivation F K K} {θ : K} (exists_theta_ne_zero : θ ≠ 0)
    (hs : ∀ a, ∃ b, θ⁻¹ * d (f a) = f b) (hK : ∀ K' : Subfield K, (∀ a, f a ∈ K') → ∀ z, z ∈ K') {m : ℕ} {φ : K}
    (h2 : Log_1 d O m (φ * θ ^ m)) (n : ℕ) (h3 : algebraMap O K π ^ n * φ ∈ f.range) : φ ∈ f.range := by
  have h_loc_21154 : algebraMap O K π ≠ 0 := fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K)).1 h))
  induction n with
  | zero => simpa using h3
  | succ n ih =>
  refine ih (by_contra fun h => ?_)
  obtain ⟨x, hx⟩ := h3
  replace hx : f x = _ := hx
  obtain ⟨K', W, k, -, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := Scheme.NumberFieldAbsoluteValues.ring Scheme.abs_value_bound_of_valuation (f : T →+* K) hf
    (ϖ := algebraMap O T π) (h := x) (fun h => h_loc_21154 (by rw [← f.commutes, h, map_zero])) hr
    (fun h4 => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 h4
      rw [map_mul, f.commutes, pow_succ', mul_assoc] at hx
      exact h ⟨b, mul_left_cancel₀ h_loc_21154 hx⟩)
    (θ⁻¹ • d) hs (by rw [RingHom.coe_coe, f.commutes]; exact mul_eq_zero_of_right _ (d.map_algebraMap π))
  have top := hK K' k
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K, ∀ z, z ∈ V ↔ ⟨z, top z⟩ ∈ W :=
    ⟨W.comap ((RingHom.id K).codRestrict K' top), fun _ => .rfl⟩
  have v1 : ∀ a : O, algebraMap O K a ∈ V := fun a => f.commutes a ▸ (hV _).2 (tez_100 (algebraMap O T a))
  have v2 : algebraMap O K π ∈ V.nonunits := V.mem_nonunits_iff_or.2 (.inr fun h =>
    (W.mem_nonunits_iff_or.1 twm_100).resolve_left (fun h => h_loc_21154 ((f.commutes π).symm.trans (congrArg Subtype.val h)))
      ((hV _).1 (by rw [← f.commutes] at h; exact h)))
  obtain ⟨c, c1, u, hu⟩ := h2 V fun a => ⟨fun ha => by_contra fun h => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hπ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
      (a := ⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left h⟩)).1 (O.inv_mem_nonunits_iff.2 (.inr h))))
    have := weighted_bounds_mul ha (weighted_bounds_mul (v1 b) v2)
    rw [← map_mul, hb] at this
    replace this : algebraMap F K a * algebraMap F K a⁻¹ ∈ V.nonunits := this
    rw [← map_mul, mul_inv_cancel₀ fun e : a = 0 => h (e ▸ O.zero_mem), map_one] at this
    simp [V.mem_nonunits_iff] at this, fun ha => v1 ⟨a, ha⟩⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := invariant_period_coefficient u (top u)
  have h4 : φ ∈ V := by
    rw [eq_div_of_mul_eq (pow_ne_zero m exists_theta_ne_zero) hu, mul_div_assoc, ← div_pow, div_right_comm, div_eq_inv_mul _ θ]
    exact mul_mem c1 (pow_mem ((hV _).2 (Subtype.ext y2 (a1 := y) (a2 := ⟨_, top _⟩) ▸ mixed_anticommutator_eq_scaled_delta)) m)
  have h5 := weighted_bounds_mul (mul_mem (pow_mem (v1 π) n) h4) v2
  rw [mul_right_comm, ← pow_succ] at h5
  refine (V.mem_nonunits_iff_or.1 h5).elim (fun e => h ?_) fun e => e (hx ▸ (hV _).2 analytic_tensor_entry)
  rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ h_loc_21154), mul_zero]
  exact zero_mem _

end number_field_valuation_condition_holds_19

theorem number_field_valuation_condition_holds_19 : valuation_condition_of_normal_level_subgroup := by
  intro k E K _ _ _ _ hK d t m _ _ _ _ L K' _ _ _ _ _ _ _ _ _ d' hadj hd _ B θ P O hO φ hφ exh_100
  have := (Scheme.abs_100 L O hO).1
  have := (k.algebra_condition E K L K' hK inferInstance hadj).1.symm
  let _ : Algebra (𝓞 E) O := ((Scheme.abs_100.toPol_101 O).comp (algebraMap (𝓞 E) (𝓞 L))).toAlgebra
  have : IsScalarTower (𝓞 E) O L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 E) O K' := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply E L K' x
  have : IsScalarTower (𝓞 E) K K' := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply E K K' x
  let f : O ⊗[𝓞 E] B →ₐ[O] K' := Algebra.TensorProduct.lift (Algebra.ofId O K')
    ((IsScalarTower.toAlgHom (𝓞 E) K K').comp B.val) fun _ _ => .all _ _
  have hf : ∀ (x : O) (b : B), f (x ⊗ₜ b) = algebraMap L K' x * algebraMap K K' b := fun _ _ => rfl
  have inj : Function.Injective f := by
    have h1 := TensorProduct.map_injective_of_flat_flat (IsScalarTower.toAlgHom (𝓞 E) O L).toLinearMap
      B.val.toLinearMap Subtype.val_injective Subtype.val_injective
    convert (Algebra.IsPushout.equiv E L K K').injective.comp
      ((IsLocalization.moduleTensorEquiv (nonZeroDivisors (𝓞 E)) E L K).symm.injective.comp h1)
    ext x
    induction x with
    | tmul x b => exact (hf x b).trans (Algebra.IsPushout.equiv_tmul E L K K' _ _).symm
    | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  have ran : ∀ x, x ∈ f.range ↔ x ∈ Submodule.span O (algebraMap K K' '' B) := fun x => by
    refine ⟨?_, fun h => Submodule.span_le (p := Subalgebra.toSubmodule f.range).2 ?_ h⟩
    · rintro ⟨x, rfl⟩
      induction x with
      | tmul x b =>
        have := Submodule.smul_mem _ x (Submodule.subset_span (R := O) (s := algebraMap K K' '' B) ⟨b, b.2, rfl⟩)
        rwa [Algebra.smul_def] at this
      | add x y hx hy => exact map_add f.toRingHom x y ▸ add_mem hx hy
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨1 ⊗ₜ ⟨b, hb⟩, (hf _ _).trans (by simp)⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have := P.fin
  have := P.exists_valuation_extension_adjoin
  have := P.red (IsLocalRing.ResidueField O)
  have : IsNoetherianRing (O ⊗[𝓞 E] B) := Algebra.FiniteType.isNoetherianRing O _
  obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors O) L _ φ hφ
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero c.2) hπ
  refine (ran φ).1 (number_field_valuation_condition_holds_19.exists_quartic_duplication_matrix f inj hπ (Scheme.NumberFieldAbsoluteValues.radical_map_maximal_ideal_of_reduced_fibers hπ.maximalIdeal_eq B) ((_root_.map_ne_zero _).2 P.ne)
    (fun x => ?_) (fun M hM z => ?_) exh_100 n ((ran _).2 ?_))
  · induction x with
    | tmul x b =>
      refine ⟨x ⊗ₜ ⟨_, P.der_100 b b.2⟩, ?_⟩
      rw [hf, hf, ← Algebra.smul_def, d'.map_smul, hd, Algebra.smul_def, map_div₀]
      ring
    | add x y hx hy =>
      obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro hx hy
      exact ⟨s + t, by rw [map_add, map_add, mul_add, hs, ht, map_add]⟩
  · have m1 : ∀ y, algebraMap K K' y ∈ M := fun y => by
      obtain ⟨s, t, -, rfl⟩ := IsFractionRing.div_surjective B y
      rw [map_div₀]
      exact div_mem (by simpa [hf] using hM (1 ⊗ₜ s)) (by simpa [hf] using hM (1 ⊗ₜ t))
    have dot_product_singleton_words : ∀ y, algebraMap L K' y ∈ M := fun y => by
      rcases O.mem_or_inv_mem y with h | h
      · simpa [hf] using hM (⟨y, h⟩ ⊗ₜ 1)
      · simpa [hf] using hM (⟨_, h⟩ ⊗ₜ 1)
    exact (IntermediateField.adjoin_le_iff (T := M.toIntermediateField dot_product_singleton_words)).2 (Set.range_subset_iff.2 m1)
      (hadj ▸ IntermediateField.mem_top)
  · rw [← map_pow, ← hw, ← Algebra.smul_def, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ hc

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
