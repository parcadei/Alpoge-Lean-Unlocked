import P.ResidueBasisLifts_M35447
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra

open w_arith.IntermediateFieldIndependence_2

def complex_constant_derivations (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | ParameterIdentities d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem derivation_eq_zero_of_transcendence_basis_1 (hD : ideal_bound_condition_2) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : ParameterIdentities d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem finite_and_finrank_eq_trdeg (hD : ideal_bound_condition_2) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (complex_constant_derivations Ω) ∧ Module.finrank Ω (complex_constant_derivations Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : complex_constant_derivations Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact derivation_eq_zero_of_transcendence_basis_1 hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, intertwine_transformed_operator⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => intertwine_transformed_operator i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def derivation_constant_field_3 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : ParameterIdentities d) :
    IntermediateField ℂ Ω where
  carrier := {z | d z = 0}
  mul_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => hd c
  inv_mem' := by
    intro a ha
    change d a = 0 at ha
    change d a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivation_eq_zero_of_vanish_on_generators (hD : ideal_bound_condition_2) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : ParameterIdentities d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ derivation_constant_field_3 d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem cartier_divisor_degree_zero : (0 : CartierDivisor k F).finrank_adjoin_le_card_of_galois_labels = 0 := by
  simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]

omit [IsCurveFunctionField k F] in
private theorem weight_single_1 (P : Place_1 k F) (n : ℤ) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n) = n := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

theorem riemann_roch_twice_canonical (hL : Bou_101) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * prime_matrix_condition_of_siegel_geometry k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.chart_compatibility k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.algebraic_extension_condition_2 k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, cartier_divisor_degree_zero, hK] at h
  unfold Frame.R
  linarith

theorem finrank_single_divisor_eq (hL : Bou_101) (P : Place_1 k F) {N : ℕ}
    (hN : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < N) :
    (Module.finrank k (galois_double_theta_translate k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - prime_matrix_condition_of_siegel_geometry k F := by
  have h := hL.field_algebra_condition_16 k F (Finsupp.single P (N : ℤ)) (by rw [weight_single_1]; exact hN)
  rw [weight_single_1] at h
  exact h

theorem exists_of_prescribed_valuation (hL : Bou_101) (P : Place_1 k F) {N : ℕ} (hN : 2 * prime_matrix_condition_of_siegel_geometry k F ≤ N + 1) :
    ∃ u ∈ galois_double_theta_translate k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.finrank_le_sum_local_contributions (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.finsupp_condition k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [weight_single_1]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : galois_double_theta_translate k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ galois_double_theta_translate k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.algebraic_extension_condition_1 k F _ u).mp hu
    rw [hL.algebraic_extension_condition_1 k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (galois_double_theta_translate k (Finsupp.single P (N : ℤ))) := hL.field_algebra_condition_18 k F _
  have := Submodule.finrank_mono hle
  omega

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra
