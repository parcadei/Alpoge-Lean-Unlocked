module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open Module Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private theorem derivation_vanishes_on_base_field (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : (minpoly ℚ c).Separable := Algebra.IsSeparable.isSeparable ℚ c
  have h0 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h1 := congrArg δ h0
  rw [Derivation.map_aeval, map_zero] at h1
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [Polynomial.aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  exact (smul_eq_zero.1 h1).resolve_left h2

private noncomputable def extend_rational_derivation (δ : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        simp [Algebra.smul_def, derivation_vanishes_on_base_field] }
    fun a b => δ.leibniz a b

private noncomputable def differential_linear_form_1 (δ : Derivation ℚ K K) : Ω[K⁄k] →ₗ[K] K :=
  (extend_rational_derivation δ).liftKaehlerDifferential

private theorem derivation_polynomial_apply (δ : Derivation ℚ K K) (v : K) :
    differential_linear_form_1 (k := k) δ (KaehlerDifferential.D k K v) = δ v := by
  simp [differential_linear_form_1, extend_rational_derivation]

private theorem differential_expansion_in_basis {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Ω[K⁄k] →ₗ[K] K) :
    φ = ∑ j, aev_100.repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ) j •
      differential_linear_form_1 (aev_100 j) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext v
  have h := congrArg (fun d : Derivation ℚ K K => Derivation.coeFnAddMonoidHom d v)
    (aev_100.sum_repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ))
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, Function.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, derivation_polynomial_apply, smul_eq_mul]
  rw [h]
  rfl

private theorem injective_of_derivation_basis {n : ℕ}
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (LinearMap.pi fun j => differential_linear_form_1 (k := k) (aev_100 j)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  refine (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
  have hj : ∀ j, differential_linear_form_1 (aev_100 j) ω = 0 := fun j => by simpa using congrFun hω j
  rw [differential_expansion_in_basis aev_100 φ]
  simp [hj]

private noncomputable def derivation_basis_volume_form {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    Ω[K⁄k] [⋀^Fin n]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.pi fun j => differential_linear_form_1 (aev_100 j))

private theorem differential_pairing_det {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (ω : Fin n → Ω[K⁄k]) :
    derivation_basis_volume_form aev_100 ω = (Matrix.of fun i j => differential_linear_form_1 (aev_100 j) (ω i)).det :=
  rfl

theorem number_field_extension_condition_holds : number_field_extension_condition_11 := by
  intro k K _ _ _ _ _ n hn aev_100
  refine ⟨exteriorPower.alternatingMapLinearEquiv (derivation_basis_volume_form aev_100), ?_, ?_⟩
  · intro v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, differential_pairing_det]
    congr 1
    ext i j
    simp [derivation_polynomial_apply]
  · have hfin : FiniteDimensional K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
    have hrank : finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
    have hsurj : Function.Surjective
        (LinearMap.pi fun j => differential_linear_form_1 (k := k) (aev_100 j)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hrank, Module.finrank_fin_fun])).1 (injective_of_derivation_basis aev_100)
    choose e he using fun i : Fin n => hsurj (Pi.single i 1)
    set E := exteriorPower.alternatingMapLinearEquiv (derivation_basis_volume_form (k := k) aev_100)
    have hE : E (exteriorPower.ιMulti K n e) = 1 := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, differential_pairing_det]
      have hm : (Matrix.of fun i j => differential_linear_form_1 (aev_100 j) (e i)) = 1 := by
        ext i j
        have := congrFun (he i) j
        simp only [LinearMap.pi_apply] at this
        simp [this, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    have hw : exteriorPower.ιMulti K n e ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hE
      exact zero_ne_one hE
    have h_loc_17868 : finrank K (⋀[K]^n Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hrank, Nat.choose_self]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hw).1 h_loc_17868 x
    rw [map_smul, hE, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]

end w_arith.V.SchemeSetting_1
