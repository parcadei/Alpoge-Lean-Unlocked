import Mathlib
import P.PadicComplexValuation_M55511

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix finite_scale_index.L LieModule LieAlgebra

section SchemeSetting_1
variable {n : ℕ} (L : IntegralLieBracket n)

def lie_bracket_carrier_1 (_L : IntegralLieBracket n) : Type := Fin n → ℂ
instance lie_bracket_carrier_1.lie_carrier_add_comm_group : AddCommGroup (lie_bracket_carrier_1 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance lie_bracket_carrier_1.is_integral_quotient_of_prime_tests : Module ℂ (lie_bracket_carrier_1 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance lie_bracket_carrier_1.fderiv_block_component : FiniteDimensional ℂ (lie_bracket_carrier_1 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def lie_bracket_carrier_1.v : lie_bracket_carrier_1 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance lie_bracket_carrier_1.mul_mem_both : LieRing (lie_bracket_carrier_1 L) :=
  { lie_bracket_carrier_1.lie_carrier_add_comm_group L with
    bracket := fun x y => (lie_bracket_carrier_1.v L).symm (ad L ℂ (lie_bracket_carrier_1.v L x) *ᵥ lie_bracket_carrier_1.v L y)
    add_lie := fun x y z => by
      apply (lie_bracket_carrier_1.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, ad_add_3, add_mulVec]
    lie_add := fun x y z => by
      apply (lie_bracket_carrier_1.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (lie_bracket_carrier_1.v L).injective
      simp only [map_zero, ad_mul_vec_self_1]
    leibniz_lie := fun x y z => by
      apply (lie_bracket_carrier_1.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact exists_section_derivative_matrix (L := L) _ _ _ }
instance lie_bracket_carrier_1.la : LieAlgebra ℂ (lie_bracket_carrier_1 L) :=
  { lie_bracket_carrier_1.is_integral_quotient_of_prime_tests L with
    lie_smul := fun c x y => by
      apply (lie_bracket_carrier_1.v L).injective
      show lie_bracket_carrier_1.v L ((lie_bracket_carrier_1.v L).symm (ad L ℂ (lie_bracket_carrier_1.v L x) *ᵥ lie_bracket_carrier_1.v L (c • y))) =
        lie_bracket_carrier_1.v L (c • (lie_bracket_carrier_1.v L).symm (ad L ℂ (lie_bracket_carrier_1.v L x) *ᵥ lie_bracket_carrier_1.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem lie_bracket_carrier_1.exists_integral_commutator_expansion (x y : lie_bracket_carrier_1 L) : lie_bracket_carrier_1.v L ⁅x, y⁆ = ad L ℂ (lie_bracket_carrier_1.v L x) *ᵥ lie_bracket_carrier_1.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem lie_bracket_carrier_1.killing_pairing_ne_zero (x y : lie_bracket_carrier_1 L) : killingForm ℂ (lie_bracket_carrier_1 L) x y = lie_bracket_carrier_1.v L x ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ lie_bracket_carrier_1.v L y := by
  rw [killingForm_apply_apply, dot_killing_mul_vec_eq_trace_2]
  have h : (LieAlgebra.ad ℂ (lie_bracket_carrier_1 L) x ∘ₗ LieAlgebra.ad ℂ (lie_bracket_carrier_1 L) y) =
      (lie_bracket_carrier_1.v L).symm.conj (Matrix.toLin' (ad L ℂ (lie_bracket_carrier_1.v L x) * ad L ℂ (lie_bracket_carrier_1.v L y))) := by
    apply LinearMap.ext; intro w
    apply (lie_bracket_carrier_1.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, lie_bracket_carrier_1.exists_integral_commutator_expansion, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem lie_bracket_carrier_1.is_killing_of_det_ne_zero (hk : (scaled_mul_mem_filtration L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (lie_bracket_carrier_1 L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : scaled_mul_mem_filtration L ℂ *ᵥ lie_bracket_carrier_1.v L x = 0 := by
      funext i
      have := h ((lie_bracket_carrier_1.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [lie_bracket_carrier_1.killing_pairing_ne_zero, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (scaled_mul_mem_filtration L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : lie_bracket_carrier_1.v L x = 0 := by
      have e : (scaled_mul_mem_filtration L ℂ)⁻¹ *ᵥ (scaled_mul_mem_filtration L ℂ *ᵥ lie_bracket_carrier_1.v L x) = lie_bracket_carrier_1.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (lie_bracket_carrier_1.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end SchemeSetting_1

section Decomp
variable {n : ℕ} (L : IntegralLieBracket n)

structure CartanRootData (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  norm_bound_operator_action : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  exists_common_valuation_denominator : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  isolate_weight_component : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  frobenius_semilinear_generation : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem FinitelyGeneratedRelAlgClosedBase.sum_eq_single_of_eq_neutral (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem CartanRootData.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (hd : CartanRootData L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [FinitelyGeneratedRelAlgClosedBase.sum_eq_single_of_eq_neutral])) i
  simpa using this

theorem CartanRootData.algebraic_independence_of_eventually (hd : CartanRootData L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, FinitelyGeneratedRelAlgClosedBase.sum_eq_single_of_eq_neutral]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem CartanRootData.ne_zero_of_order_eq_one (hd : CartanRootData L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem CartanRootData.nz (hd : CartanRootData L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.exists_common_valuation_denominator _ fun s hs => by rw [hd.isolate_weight_component s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero i 1 (by rwa [one_smul]))

def abelian_lie_subalgebra (norm_bound_operator_action : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (lie_bracket_carrier_1 L) :=
  { T.comap (lie_bracket_carrier_1.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show lie_bracket_carrier_1.v L ⁅a, b⁆ ∈ T
      rw [lie_bracket_carrier_1.exists_integral_commutator_expansion, norm_bound_operator_action (lie_bracket_carrier_1.v L a) ha (lie_bracket_carrier_1.v L b) hb]; exact T.zero_mem }

theorem abelian_lie_subalgebra.pow_mul_mem_of_span_mul_le (norm_bound_operator_action : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : lie_bracket_carrier_1 L) :
    a ∈ abelian_lie_subalgebra (L := L) norm_bound_operator_action ↔ lie_bracket_carrier_1.v L a ∈ T := Iff.rfl

instance abelian_lie_subalgebra.lie_abelian_of_ad_vanishes (norm_bound_operator_action : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (abelian_lie_subalgebra (L := L) norm_bound_operator_action) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (lie_bracket_carrier_1.v L).injective
    rw [LieSubalgebra.coe_bracket, lie_bracket_carrier_1.exists_integral_commutator_expansion, norm_bound_operator_action (lie_bracket_carrier_1.v L a) a.2 (lie_bracket_carrier_1.v L b) b.2]
    simp⟩

theorem CartanRootData.is_cartan_of_double_bracket (hd : CartanRootData L T m z α) : (abelian_lie_subalgebra hd.norm_bound_operator_action).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.frobenius_semilinear_generation (lie_bracket_carrier_1.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((lie_bracket_carrier_1.v L).symm s) (by rw [abelian_lie_subalgebra.pow_mul_mem_of_span_mul_le, LinearEquiv.apply_symm_apply]; exact hs)
    rw [abelian_lie_subalgebra.pow_mul_mem_of_span_mul_le, lie_bracket_carrier_1.exists_integral_commutator_expansion, LinearEquiv.apply_symm_apply, ad_mul_vec_eq_neg_swap] at h1
    have h2 : ad L ℂ s *ᵥ lie_bracket_carrier_1.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ lie_bracket_carrier_1.v L x = ∑ i, (c i * α i s) • z i := by
      have : lie_bracket_carrier_1.v L x = (lie_bracket_carrier_1.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.norm_bound_operator_action _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.isolate_weight_component s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, eva_108⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right eva_108
  rw [abelian_lie_subalgebra.pow_mul_mem_of_span_mul_le]
  simpa [c0] using hc

theorem CartanRootData.pow_mul_mem_of_span_mul_le (hd : CartanRootData L T m z α) (χ : abelian_lie_subalgebra hd.norm_bound_operator_action → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (lie_bracket_carrier_1.v L h)) :
    (lie_bracket_carrier_1.v L).symm (z i) ∈ genWeightSpace (lie_bracket_carrier_1 L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (lie_bracket_carrier_1.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, lie_bracket_carrier_1.exists_integral_commutator_expansion, LinearEquiv.apply_symm_apply, map_zero,
    hd.isolate_weight_component (lie_bracket_carrier_1.v L h) h.2 i, sub_self]

def CartanRootData.coordinate_weight (hd : CartanRootData L T m z α) (i : Fin m) : Weight ℂ (abelian_lie_subalgebra hd.norm_bound_operator_action) (lie_bracket_carrier_1 L) where
  toFun h := α i (lie_bracket_carrier_1.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.pow_mul_mem_of_span_mul_le _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.ne_zero_of_order_eq_one i
    simpa using congrArg (lie_bracket_carrier_1.v L) h1

theorem CartanRootData.coordinate_weight_eq_root (hd : CartanRootData L T m z α) (i : Fin m) (h : abelian_lie_subalgebra hd.norm_bound_operator_action) : hd.coordinate_weight i h = α i (lie_bracket_carrier_1.v L h) := rfl

theorem CartanRootData.coordinate_weight_nonzero_1 (hd : CartanRootData L T m z α) (i : Fin m) : (hd.coordinate_weight i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, eva_108⟩ := hd.nz i
  have := congrFun h0 ⟨(lie_bracket_carrier_1.v L).symm s, by rw [abelian_lie_subalgebra.pow_mul_mem_of_span_mul_le, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply eva_108
  simpa [CartanRootData.coordinate_weight_eq_root] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem FinitelyGeneratedRelAlgClosedBase.triangularizable_cartan_property {K RationalMatrixFamilyBounds : Type} [Field K] [CharZero K] [LieRing RationalMatrixFamilyBounds] [LieAlgebra K RationalMatrixFamilyBounds] [LieAlgebra.IsKilling K RationalMatrixFamilyBounds]
    [FiniteDimensional K RationalMatrixFamilyBounds] {H : LieSubalgebra K RationalMatrixFamilyBounds} [H.IsCartanSubalgebra] [IsTriangularizable K H RationalMatrixFamilyBounds]
    (α β : Weight K H RationalMatrixFamilyBounds) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K RationalMatrixFamilyBounds := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace RationalMatrixFamilyBounds (f k) : LieSubmodule K H RationalMatrixFamilyBounds) : Submodule K RationalMatrixFamilyBounds) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := RationalMatrixFamilyBounds))).comp hf
  have eva_108 : ∀ k, ((genWeightSpace RationalMatrixFamilyBounds (f k) : LieSubmodule K H RationalMatrixFamilyBounds) : Submodule K RationalMatrixFamilyBounds) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv eva_108), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : IntegralLieBracket n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem CartanRootData.inj (hd : CartanRootData L T m z α) (hk : (scaled_mul_mem_filtration L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := lie_bracket_carrier_1.is_killing_of_det_ne_zero L hk
  haveI := hd.is_cartan_of_double_bracket
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.coordinate_weight i) (hd.coordinate_weight_nonzero_1 i)
  have hi : (lie_bracket_carrier_1.v L).symm (z i) ∈ rootSpace (abelian_lie_subalgebra hd.norm_bound_operator_action) (hd.coordinate_weight i) := hd.pow_mul_mem_of_span_mul_le _ i fun _ => rfl
  have hj : (lie_bracket_carrier_1.v L).symm (z j) ∈ rootSpace (abelian_lie_subalgebra hd.norm_bound_operator_action) (hd.coordinate_weight i) :=
    hd.pow_mul_mem_of_span_mul_le _ j fun x => by rw [CartanRootData.coordinate_weight_eq_root]; exact h _ x.2
  have mul_vec_mem_kernel : (⟨_, hi⟩ : rootSpace (abelian_lie_subalgebra hd.norm_bound_operator_action) (hd.coordinate_weight i)) ≠ 0 := by
    intro h0
    apply hd.ne_zero_of_order_eq_one i
    have := congrArg (fun x : rootSpace (abelian_lie_subalgebra hd.norm_bound_operator_action) (hd.coordinate_weight i) => lie_bracket_carrier_1.v L (x : lie_bracket_carrier_1 L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ mul_vec_mem_kernel).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (abelian_lie_subalgebra hd.norm_bound_operator_action) (hd.coordinate_weight i) => lie_bracket_carrier_1.v L (x : lie_bracket_carrier_1 L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.algebraic_independence_of_eventually hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem CartanRootData.root_pairing_integrality (hd : CartanRootData L T m z α) (hk : (scaled_mul_mem_filtration L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := lie_bracket_carrier_1.is_killing_of_det_ne_zero L hk
  haveI := hd.is_cartan_of_double_bracket
  set H := abelian_lie_subalgebra hd.norm_bound_operator_action
  have he : (lie_bracket_carrier_1.v L).symm (z i) ∈ rootSpace H (hd.coordinate_weight i) := hd.pow_mul_mem_of_span_mul_le _ i fun _ => rfl
  have hf : (lie_bracket_carrier_1.v L).symm (z j) ∈ rootSpace H (-(hd.coordinate_weight i)) :=
    hd.pow_mul_mem_of_span_mul_le _ j fun x => by rw [Pi.neg_apply, CartanRootData.coordinate_weight_eq_root]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.coordinate_weight i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ z j) • lie_bracket_carrier_1.v L (t : lie_bracket_carrier_1 L) := by
    have := congrArg (lie_bracket_carrier_1.v L) hl
    rwa [lie_bracket_carrier_1.exists_integral_commutator_expansion, map_smul, lie_bracket_carrier_1.killing_pairing_ne_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.coordinate_weight i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.coordinate_weight_nonzero_1 i)
  have com_102 : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ z j) * hd.coordinate_weight k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, CartanRootData.coordinate_weight_eq_root]
  refine ⟨by rw [com_102]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.coordinate_weight i) (hd.coordinate_weight k) : ℤ) - 2 * chainTopCoeff (hd.coordinate_weight i) (hd.coordinate_weight k), ?_, ?_⟩
  · have co_mul_vec_eq_map_of_real_mul_vec := apply_coroot_eq_cast' (hd.coordinate_weight i) (hd.coordinate_weight k)
    have h_le_7004 : (hd.coordinate_weight k) (coroot (hd.coordinate_weight i)) = 2 * (hd.coordinate_weight i t)⁻¹ * hd.coordinate_weight k t := by
      have hcd : coroot (hd.coordinate_weight i) = 2 • ((hd.coordinate_weight i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.coordinate_weight k) (coroot (hd.coordinate_weight i)) = Weight.toLinear ℂ H (lie_bracket_carrier_1 L) (hd.coordinate_weight k) (coroot (hd.coordinate_weight i)) := rfl
      have e2 : (hd.coordinate_weight k) t = Weight.toLinear ℂ H (lie_bracket_carrier_1 L) (hd.coordinate_weight k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [com_102, com_102, ← co_mul_vec_eq_map_of_real_mul_vec, h_le_7004]
    field_simp
  · have h1 := FinitelyGeneratedRelAlgClosedBase.triangularizable_cartan_property (hd.coordinate_weight i) (hd.coordinate_weight k) (hd.coordinate_weight_nonzero_1 i)
    have h2 := chainTopCoeff_le_chainLength (hd.coordinate_weight i) (hd.coordinate_weight k)
    have h3 : Module.finrank ℂ (lie_bracket_carrier_1 L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section eigenspace_rank_and_decomposition_laws
open Polynomial
variable {n : ℕ}

theorem FinitelyGeneratedRelAlgClosedBase.pow_mul_vec_eigenvector (Δ : transform_compatible n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem FinitelyGeneratedRelAlgClosedBase.aeval_mul_vec_eigenvector (Δ : transform_compatible n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      FinitelyGeneratedRelAlgClosedBase.pow_mul_vec_eigenvector Δ h, smul_smul]

def FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (Δ : transform_compatible n ℂ) (S : Finset ℂ) (l : ℂ) : transform_compatible n ℂ := aeval Δ (Lagrange.basis S id l)

theorem FinitelyGeneratedRelAlgClosedBase.sum_spectral_weights_eq_one (Δ : transform_compatible n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence Δ S l = 1 := by
  simp only [FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem FinitelyGeneratedRelAlgClosedBase.sub_smul_mul_projector_eq_zero (Δ : transform_compatible n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence, ← map_mul, e2, map_mul, hn, mul_zero]

theorem FinitelyGeneratedRelAlgClosedBase.spectral_projector_mul_vec (Δ : transform_compatible n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence, FinitelyGeneratedRelAlgClosedBase.aeval_mul_vec_eigenvector Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end eigenspace_rank_and_decomposition_laws

section Delta
open Polynomial
variable {n : ℕ} (δ : transform_compatible n ℚ)

def FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection : transform_compatible n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def FinitelyGeneratedRelAlgClosedBase.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ - l • 1).mulVecLin

theorem FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff {l : ℂ} {v : Fin n → ℂ} : v ∈ FinitelyGeneratedRelAlgClosedBase.E δ l ↔ FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ v = l • v := by
  rw [FinitelyGeneratedRelAlgClosedBase.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem FinitelyGeneratedRelAlgClosedBase.aeval_complexification_1 (p : ℚ[X]) : aeval (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : transform_compatible n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem FinitelyGeneratedRelAlgClosedBase.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem FinitelyGeneratedRelAlgClosedBase.minpoly_splits_complex : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem FinitelyGeneratedRelAlgClosedBase.prod_linear_eq_minpoly (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have h_monic_17 := (minpoly.monic (FinitelyGeneratedRelAlgClosedBase.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (FinitelyGeneratedRelAlgClosedBase.minpoly_splits_complex δ)
  have height_bound_prod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_17 hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using height_bound_prod

theorem FinitelyGeneratedRelAlgClosedBase.aeval_nodal_eq_zero (hsep : (minpoly ℚ δ).Separable) : aeval (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (Lagrange.nodal (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) id) = 0 := by
  rw [FinitelyGeneratedRelAlgClosedBase.prod_linear_eq_minpoly δ hsep, aeval_map_algebraMap, FinitelyGeneratedRelAlgClosedBase.aeval_complexification_1, minpoly.aeval]
  ext i j; simp

theorem FinitelyGeneratedRelAlgClosedBase.exists_finite_eval_expansion {l : ℂ} : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (FinitelyGeneratedRelAlgClosedBase.int δ)), h⟩⟩

theorem FinitelyGeneratedRelAlgClosedBase.card_chart_eq_minpoly_degree (hsep : (minpoly ℚ δ).Separable) : (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (FinitelyGeneratedRelAlgClosedBase.minpoly_splits_complex δ), natDegree_map]

theorem FinitelyGeneratedRelAlgClosedBase.linearized_chart_ne_zero_of_independent (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, FinitelyGeneratedRelAlgClosedBase.card_chart_eq_minpoly_degree δ hsep]
  exact minpoly.natDegree_pos (FinitelyGeneratedRelAlgClosedBase.int δ)

theorem FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : ∃ v ≠ 0, FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (FinitelyGeneratedRelAlgClosedBase.exists_finite_eval_expansion δ).1 hl, zero_mul]
  have h2 : (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ).charpoly.eval l = 0 := by
    have e : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, wed_100, h⟩ := h2
  refine ⟨v, wed_100, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (y : Fin n → ℂ) :
    FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y ∈ FinitelyGeneratedRelAlgClosedBase.E δ l := by
  have h := congrArg (· *ᵥ y) (FinitelyGeneratedRelAlgClosedBase.sub_smul_mul_projector_eq_zero (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.aeval_nodal_eq_zero δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [FinitelyGeneratedRelAlgClosedBase.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem FinitelyGeneratedRelAlgClosedBase.spectral_projection_fixes_eigenvector_1 {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) {v : Fin n → ℂ} (wed_100 : v ∈ FinitelyGeneratedRelAlgClosedBase.E δ l) :
    FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ v = v := by
  rw [FinitelyGeneratedRelAlgClosedBase.spectral_projector_mul_vec _ hl hl ((FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff δ).1 wed_100), if_pos rfl]

theorem FinitelyGeneratedRelAlgClosedBase.spectral_projection_kills_eigenvector {l μ : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (hμ : μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (eva_108 : μ ≠ l) {v : Fin n → ℂ}
    (wed_100 : v ∈ FinitelyGeneratedRelAlgClosedBase.E δ μ) : FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ v = 0 := by
  rw [FinitelyGeneratedRelAlgClosedBase.spectral_projector_mul_vec _ hl hμ ((FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff δ).1 wed_100), if_neg eva_108]

theorem FinitelyGeneratedRelAlgClosedBase.trace_projector_eq_finrank (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l).trace = (Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (FinitelyGeneratedRelAlgClosedBase.E δ l) (Matrix.toLin' (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hsep hl y,
     fun v wed_100 => by rw [Matrix.toLin'_apply]; exact FinitelyGeneratedRelAlgClosedBase.spectral_projection_fixes_eigenvector_1 δ hl wed_100⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem FinitelyGeneratedRelAlgClosedBase.sum_finrank_eigenspaces (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ l) = n := by
  have h := congrArg Matrix.trace (FinitelyGeneratedRelAlgClosedBase.sum_spectral_weights_eq_one (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.linearized_chart_ne_zero_of_independent δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => FinitelyGeneratedRelAlgClosedBase.trace_projector_eq_finrank δ hsep hl] at h
  exact_mod_cast h

end Delta

section BoundedCoefficientFamily
variable {n : ℕ}

def FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply (x : Fin n → ℚ) (i : Fin n) : FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses x i = (x i : ℂ) := by
  simp [FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses]

theorem FinitelyGeneratedRelAlgClosedBase.rat_cast_mul_eq_smul (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem FinitelyGeneratedRelAlgClosedBase.mem_span_of_kernel {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      FinitelyGeneratedRelAlgClosedBase.rat_cast_mul_eq_smul, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have wed_100 : v = ∑ k ∈ F, b k • FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply, mul_comm, FinitelyGeneratedRelAlgClosedBase.rat_cast_mul_eq_smul]
  rw [wed_100]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem FinitelyGeneratedRelAlgClosedBase.linear_independent_complexification {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), FinitelyGeneratedRelAlgClosedBase.rat_cast_mul_eq_smul, map_smul, smul_eq_mul, mul_comm]

theorem FinitelyGeneratedRelAlgClosedBase.finrank_span_complexification (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses '' (W : Set (Fin n → ℚ)))) := by
  let auxiliary_coefficient_bound := Module.finBasis ℚ W
  have hli := FinitelyGeneratedRelAlgClosedBase.linear_independent_complexification (fun k => (auxiliary_coefficient_bound k : Fin n → ℚ)) (auxiliary_coefficient_bound.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (auxiliary_coefficient_bound k).2, rfl⟩

end BoundedCoefficientFamily

section Setup
open Polynomial
variable {n : ℕ} (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation : Prop where
  hk : (scaled_mul_mem_filtration L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  dif_105 : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def FinitelyGeneratedRelAlgClosedBase.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses '' (𝔱 : Set (Fin n → ℚ)))

theorem FinitelyGeneratedRelAlgClosedBase.encoded_predicate_apply (x : Fin n → ℚ) : FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses x = fun i => (x i : ℂ) := funext fun i => FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply x i

theorem FinitelyGeneratedRelAlgClosedBase.ad_rat_cast_3 (x : Fin n → ℚ) : ad L ℂ (FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply, Matrix.sum_apply]

theorem FinitelyGeneratedRelAlgClosedBase.field_map_mul_vec (x : Fin n → ℚ) : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses x = FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses (δ *ᵥ x) := by
  rw [FinitelyGeneratedRelAlgClosedBase.encoded_predicate_apply, FinitelyGeneratedRelAlgClosedBase.encoded_predicate_apply]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection, Function.comp_def] using h.symm

theorem FinitelyGeneratedRelAlgClosedBase.projection_mul_vec_identity (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) (v : Fin n → ℂ) : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ * ad L ℂ v = ad L ℂ (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ v) * FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] transform_compatible n ℂ := (LinearMap.mulLeft ℂ (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ)).comp (matrix_to_derivation_polynomial L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] transform_compatible n ℂ := (LinearMap.mulRight ℂ (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ)).comp ((matrix_to_derivation_polynomial L ℂ).comp (Matrix.toLin' (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← ad_eq_structure_matrix, FinitelyGeneratedRelAlgClosedBase.field_map_mul_vec, FinitelyGeneratedRelAlgClosedBase.ad_rat_cast_3]
    have h := congrArg (fun M : transform_compatible n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← ad_eq_structure_matrix] using this

theorem FinitelyGeneratedRelAlgClosedBase.bracket_mem_product_eigenspace (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ FinitelyGeneratedRelAlgClosedBase.E δ a) (hw : w ∈ FinitelyGeneratedRelAlgClosedBase.E δ b) :
    ad L ℂ u *ᵥ w ∈ FinitelyGeneratedRelAlgClosedBase.E δ (a * b) := by
  rw [FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff] at *
  rw [mulVec_mulVec, FinitelyGeneratedRelAlgClosedBase.projection_mul_vec_identity hs, ← mulVec_mulVec, hw, hu, ad_smul_of_comm_ring, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem FinitelyGeneratedRelAlgClosedBase.cubic_splitting_bound (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) : FinitelyGeneratedRelAlgClosedBase.T 𝔱 ≤ FinitelyGeneratedRelAlgClosedBase.E δ 1 := by
  rw [FinitelyGeneratedRelAlgClosedBase.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff, FinitelyGeneratedRelAlgClosedBase.field_map_mul_vec, (hs.ht a).1 ha, one_smul]

theorem FinitelyGeneratedRelAlgClosedBase.error_le_of_box_approximation (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) : FinitelyGeneratedRelAlgClosedBase.E δ 1 ≤ FinitelyGeneratedRelAlgClosedBase.T 𝔱 := by
  intro v wed_100
  rw [FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff, one_smul] at wed_100
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ - 1 := by
      ext i j; simp [FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, wed_100, one_mulVec, sub_self]
  have := FinitelyGeneratedRelAlgClosedBase.mem_span_of_kernel (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem FinitelyGeneratedRelAlgClosedBase.approximation_at_one (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) : FinitelyGeneratedRelAlgClosedBase.E δ 1 = FinitelyGeneratedRelAlgClosedBase.T 𝔱 := le_antisymm (FinitelyGeneratedRelAlgClosedBase.error_le_of_box_approximation hs) (FinitelyGeneratedRelAlgClosedBase.cubic_splitting_bound hs)

theorem FinitelyGeneratedRelAlgClosedBase.eigencomponent_mem_of_add_mem (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (wed_100 : v ≠ 0) (h : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ v = μ • v) :
    μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ := by
  have e := FinitelyGeneratedRelAlgClosedBase.aeval_mul_vec_eigenvector (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (Lagrange.nodal (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) id) h
  rw [FinitelyGeneratedRelAlgClosedBase.aeval_nodal_eq_zero δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e wed_100

theorem FinitelyGeneratedRelAlgClosedBase.frame_coeff_ne_zero_of_not_translated (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [ad_zero_2]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) : (1 : ℂ) ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (FinitelyGeneratedRelAlgClosedBase.frame_coeff_ne_zero_of_not_translated hs)
  refine FinitelyGeneratedRelAlgClosedBase.eigencomponent_mem_of_add_mem hs (v := FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [FinitelyGeneratedRelAlgClosedBase.rational_vector_cast_apply] at this
    simpa using this
  · rw [FinitelyGeneratedRelAlgClosedBase.field_map_mul_vec, (hs.ht a).1 ha, one_smul]

theorem FinitelyGeneratedRelAlgClosedBase.one_le_chart_finrank (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : 1 ≤ Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ l) := by
  obtain ⟨v, wed_100, h⟩ := FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply wed_100
  have : v ∈ FinitelyGeneratedRelAlgClosedBase.E δ l := (FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem FinitelyGeneratedRelAlgClosedBase.finrank_eigenspace_eq_one (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ l) = 1 := by
  classical
  have hsum := FinitelyGeneratedRelAlgClosedBase.sum_finrank_eigenspaces δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ 1) := by rw [FinitelyGeneratedRelAlgClosedBase.approximation_at_one hs]; exact FinitelyGeneratedRelAlgClosedBase.finrank_span_complexification 𝔱
  have hcard := FinitelyGeneratedRelAlgClosedBase.card_chart_eq_minpoly_degree δ hs.hsep
  have hce : ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase 1).card = (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1 := Finset.card_erase_of_mem (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase 1, Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ μ) ≤ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase 1).card := by omega
  by_contra eva_108
  have hlt : ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase 1).card < ∑ μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase 1, Module.finrank ℂ (FinitelyGeneratedRelAlgClosedBase.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => FinitelyGeneratedRelAlgClosedBase.one_le_chart_finrank hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := FinitelyGeneratedRelAlgClosedBase.one_le_chart_finrank hs hl
    omega
  omega

end Setup

section binary_value_condition_2
open Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.spectral_projector_ne_zero {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l ≠ 0 := by
  obtain ⟨v, wed_100, h⟩ := FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix δ hl
  intro h0; apply wed_100
  rw [← FinitelyGeneratedRelAlgClosedBase.spectral_projection_fixes_eigenvector_1 δ hl ((FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff δ).2 h), h0, zero_mulVec]

def FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates (δ : transform_compatible n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ Pi.single j 1 ≠ 0 then FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem FinitelyGeneratedRelAlgClosedBase.coordinates_ne_of_apply_ne {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l ≠ 0 := by
  have h : ∃ j, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply FinitelyGeneratedRelAlgClosedBase.spectral_projector_ne_zero hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates, dif_pos h]
  exact h.choose_spec

theorem FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l ∈ FinitelyGeneratedRelAlgClosedBase.E δ l := by
  rw [FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates]
  split_ifs with h
  · exact FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hsep hl _
  · exact (FinitelyGeneratedRelAlgClosedBase.E δ l).zero_mem

theorem FinitelyGeneratedRelAlgClosedBase.bracket_coordinates_smul (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ FinitelyGeneratedRelAlgClosedBase.E δ l) :
    ∃ c : ℂ, w = c • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l := by
  have hz : (⟨_, FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hs.hsep hl⟩ : FinitelyGeneratedRelAlgClosedBase.E δ l) ≠ 0 := fun h0 => FinitelyGeneratedRelAlgClosedBase.coordinates_ne_of_apply_ne hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (FinitelyGeneratedRelAlgClosedBase.finrank_eigenspace_eq_one hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l) h.choose / FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l h.choose
      map_add' := fun y y' => by simp only [ad_add_3, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [ad_smul_of_comm_ring, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem FinitelyGeneratedRelAlgClosedBase.adjoint_chart_relation {l c : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l = c • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l) :
    FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ l y = c := by
  have h0 : ∃ k, FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact FinitelyGeneratedRelAlgClosedBase.coordinates_ne_of_apply_ne hl (funext hc)
  rw [FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling, dif_pos h0]
  show (ad L ℂ y *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l) h0.choose / FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem FinitelyGeneratedRelAlgClosedBase.scaled_adjoint_coordinates_formula (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱) :
    ad L ℂ s *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l = FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ l s • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l := by
  have hm : ad L ℂ s *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l ∈ FinitelyGeneratedRelAlgClosedBase.E δ l := by
    have := FinitelyGeneratedRelAlgClosedBase.bracket_mem_product_eigenspace hs (a := 1) (b := l) (by rw [FinitelyGeneratedRelAlgClosedBase.approximation_at_one hs]; exact hs') (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := FinitelyGeneratedRelAlgClosedBase.bracket_coordinates_smul hs hl h1 hm
  rw [FinitelyGeneratedRelAlgClosedBase.adjoint_chart_relation hl hc, hc]

theorem FinitelyGeneratedRelAlgClosedBase.norm_bound_operator_action (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱) (h' : s' ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [FinitelyGeneratedRelAlgClosedBase.ad_rat_cast_3, FinitelyGeneratedRelAlgClosedBase.encoded_predicate_apply]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [ad_zero_2, zero_mulVec]
  | add x x' _ _ hx hx' => rw [ad_add_3, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [ad_smul_of_comm_ring, smul_mulVec, hx, smul_zero]

end binary_value_condition_2

section padic_operator_condition
open Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.exists_common_valuation_denominator (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱 := by
  classical
  let evaluate_at := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (evaluate_at p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses (evaluate_at p.1)) (Submodule.subset_span ⟨_, (evaluate_at p.1).2, rfl⟩)) p.2
    rw [FinitelyGeneratedRelAlgClosedBase.ad_rat_cast_3] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := FinitelyGeneratedRelAlgClosedBase.mem_span_of_kernel M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (evaluate_at k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (evaluate_at.repr ⟨x, hx⟩ k) • (evaluate_at k : Fin n → ℚ) := by
    have := congrArg Subtype.val (evaluate_at.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, ad_sum_1, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ad_smul_of_comm_ring, smul_mulVec, hk, smul_zero]

def FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition (δ : transform_compatible n ℚ) : Finset ℂ := (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase 1
def FinitelyGeneratedRelAlgClosedBase.lam (δ : transform_compatible n ℚ) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : ℂ := ((FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).equivFin.symm i : ℂ)

theorem FinitelyGeneratedRelAlgClosedBase.lambda_mem_spectrum (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.lam δ i ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ := ((FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).equivFin.symm i).2
theorem FinitelyGeneratedRelAlgClosedBase.lam_mem_chart (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.lam δ i ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ := Finset.mem_of_mem_erase (FinitelyGeneratedRelAlgClosedBase.lambda_mem_spectrum i)
theorem FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.lam δ i ≠ 1 := Finset.ne_of_mem_erase (FinitelyGeneratedRelAlgClosedBase.lambda_mem_spectrum i)
theorem FinitelyGeneratedRelAlgClosedBase.lambda_injective : Function.Injective (FinitelyGeneratedRelAlgClosedBase.lam δ) := fun i j h =>
  (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).equivFin.symm.injective (Subtype.ext h)
theorem FinitelyGeneratedRelAlgClosedBase.exists_index_of_eigenvalue {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ) : ∃ i, FinitelyGeneratedRelAlgClosedBase.lam δ i = l :=
  ⟨(FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).equivFin ⟨l, hl⟩, by simp [FinitelyGeneratedRelAlgClosedBase.lam]⟩
theorem FinitelyGeneratedRelAlgClosedBase.sum_lambda_eq_sum_spectrum {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (FinitelyGeneratedRelAlgClosedBase.lam δ i) = ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ, f l := by
  rw [← Finset.sum_coe_sort (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ)]
  exact Fintype.sum_equiv (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).equivFin.symm _ _ (fun i => rfl)

theorem FinitelyGeneratedRelAlgClosedBase.eigenspace_coordinate_lambda (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) = FinitelyGeneratedRelAlgClosedBase.lam δ i • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) :=
  (FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff δ).1 (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i))

theorem FinitelyGeneratedRelAlgClosedBase.exists_approx_of_decomposition_invariant (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) : CartanRootData L (FinitelyGeneratedRelAlgClosedBase.T 𝔱) (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card (fun i => FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i))
    (fun i => FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ i)) where
  norm_bound_operator_action s h1 s' h2 := FinitelyGeneratedRelAlgClosedBase.norm_bound_operator_action hs h1 h2
  exists_common_valuation_denominator y hy := FinitelyGeneratedRelAlgClosedBase.exists_common_valuation_denominator hs y hy
  isolate_weight_component s h i := FinitelyGeneratedRelAlgClosedBase.scaled_adjoint_coordinates_formula hs (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i) h
  frobenius_semilinear_generation y := by
    have hc : ∀ i, ∃ c : ℂ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i) *ᵥ y = c • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) := fun i =>
      FinitelyGeneratedRelAlgClosedBase.bracket_coordinates_smul hs (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i) (FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) 1 *ᵥ y + ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (FinitelyGeneratedRelAlgClosedBase.sum_spectral_weights_eq_one (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.linearized_chart_ne_zero_of_independent δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) = ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y := by
      rw [← FinitelyGeneratedRelAlgClosedBase.sum_lambda_eq_sum_spectrum]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← FinitelyGeneratedRelAlgClosedBase.approximation_at_one hs]
    exact FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hs.hsep (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs) y
  ind c hc := by
    funext j
    have e1 : FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ j) *ᵥ ∑ i, c i • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) = c j • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, FinitelyGeneratedRelAlgClosedBase.spectral_projector_mul_vec _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j) (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j) (FinitelyGeneratedRelAlgClosedBase.eigenspace_coordinate_lambda hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, FinitelyGeneratedRelAlgClosedBase.spectral_projector_mul_vec _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j) (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.eigenspace_coordinate_lambda hs i),
          if_neg (FinitelyGeneratedRelAlgClosedBase.lambda_injective.ne hij), smul_zero]
      · simp
    have e2 := FinitelyGeneratedRelAlgClosedBase.spectral_projection_kills_eigenvector δ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j) (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs) (Ne.symm (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 j))
      (by rw [FinitelyGeneratedRelAlgClosedBase.approximation_at_one hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (FinitelyGeneratedRelAlgClosedBase.coordinates_ne_of_apply_ne (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j))

end padic_operator_condition

section Pos
open Complex
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.quadratic_form_re_im (B : transform_compatible n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem FinitelyGeneratedRelAlgClosedBase.re_quadratic_form_pos (B : transform_compatible n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [FinitelyGeneratedRelAlgClosedBase.quadratic_form_re_im]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have wed_100 : (fun i => (z i).im) ≠ 0 := by
      intro wed_100; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun wed_100 i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 wed_100]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem FinitelyGeneratedRelAlgClosedBase.eigenvalue_norm_eq_one (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ homogeneous_system_of_integral_extension L) (hfix : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : transform_compatible n ℝ := -(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ
  set A := ad L ℂ (block_mem_lie_algebra_iff x)
  have hBc : B.map ofReal = -(scaled_mul_mem_filtration L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [complex_filtration_equals_real_image, show A = (ad L ℝ x).map ofReal from ad_complexification x]
    rfl
  have dif_105 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.dif_105
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dif_105)
  have hk : Δᵀ * scaled_mul_mem_filtration L ℂ * Δ = scaled_mul_mem_filtration L ℂ := SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (fun v => FinitelyGeneratedRelAlgClosedBase.projection_mul_vec_identity hs v) hinv
  have hA : Δ * A = A * Δ := by rw [FinitelyGeneratedRelAlgClosedBase.projection_mul_vec_identity hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have h_loc_23349 : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have h_loc_6437 : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [h_loc_6437, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h_loc_23349]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := FinitelyGeneratedRelAlgClosedBase.re_quadratic_form_pos B hx.2 hz
  have h_ne_zero_368 : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ h_ne_zero_368 (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open finite_scale_index
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : σ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ := by
  rw [FinitelyGeneratedRelAlgClosedBase.exists_finite_eval_expansion] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem FinitelyGeneratedRelAlgClosedBase.eventually_map_ne_zero {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem FinitelyGeneratedRelAlgClosedBase.star_eq_inv_of_norm_one {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱
  det_ne_zero_1 : (scaled_mul_mem_filtration L ℂ).det ≠ 0
  hu : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖l‖ = 1

theorem FinitelyGeneratedRelAlgClosedBase.star_lambda_mem_spectrum (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : star (FinitelyGeneratedRelAlgClosedBase.lam δ i) ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ := by
  refine Finset.mem_erase.2 ⟨fun h => FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i ?_, FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart (starRingEnd ℂ) (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound (δ : transform_compatible n ℚ) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card :=
  if h : star (FinitelyGeneratedRelAlgClosedBase.lam δ i) ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ then (FinitelyGeneratedRelAlgClosedBase.exists_index_of_eigenvalue h).choose else i

theorem FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) = star (FinitelyGeneratedRelAlgClosedBase.lam δ i) := by
  rw [FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound, dif_pos (FinitelyGeneratedRelAlgClosedBase.star_lambda_mem_spectrum hy i)]; exact (FinitelyGeneratedRelAlgClosedBase.exists_index_of_eigenvalue (FinitelyGeneratedRelAlgClosedBase.star_lambda_mem_spectrum hy i)).choose_spec

theorem FinitelyGeneratedRelAlgClosedBase.index_involution (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) = i :=
  FinitelyGeneratedRelAlgClosedBase.lambda_injective (by rw [FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy, FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy, star_star])

theorem FinitelyGeneratedRelAlgClosedBase.eigenvalue_product_eq_one (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.lam δ i * FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) = 1 := by
  have h := hy.hu _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)
  rw [FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy, FinitelyGeneratedRelAlgClosedBase.star_eq_inv_of_norm_one h, mul_inv_cancel₀ (FinitelyGeneratedRelAlgClosedBase.eventually_map_ne_zero h)]

theorem FinitelyGeneratedRelAlgClosedBase.operator_matrix_comp (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) {i j : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card} (h : FinitelyGeneratedRelAlgClosedBase.lam δ i * FinitelyGeneratedRelAlgClosedBase.lam δ j = 1) : j = FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i :=
  FinitelyGeneratedRelAlgClosedBase.lambda_injective (by rw [FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy, FinitelyGeneratedRelAlgClosedBase.star_eq_inv_of_norm_one (hy.hu _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i))]; exact eq_inv_of_mul_eq_one_right h)

theorem FinitelyGeneratedRelAlgClosedBase.conj_bilinear_eq (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ FinitelyGeneratedRelAlgClosedBase.E δ a) (hw : w ∈ FinitelyGeneratedRelAlgClosedBase.E δ b) :
    (a * b) * (u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w) = u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w := by
  set Δ := FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ
  have dif_105 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.dif_105
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dif_105)
  have hk : Δᵀ * scaled_mul_mem_filtration L ℂ * Δ = scaled_mul_mem_filtration L ℂ := SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (fun v => FinitelyGeneratedRelAlgClosedBase.projection_mul_vec_identity hs v) hinv
  rw [FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff] at hu hw
  calc (a * b) * (u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * scaled_mul_mem_filtration L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem FinitelyGeneratedRelAlgClosedBase.killing_orthogonal_of_mul_ne_one (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ FinitelyGeneratedRelAlgClosedBase.E δ a) (hw : w ∈ FinitelyGeneratedRelAlgClosedBase.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w = 0 := by
  have := FinitelyGeneratedRelAlgClosedBase.conj_bilinear_eq hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem FinitelyGeneratedRelAlgClosedBase.killing_pairing_ne_zero (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) ≠ 0 := by
  intro h0
  have hd := FinitelyGeneratedRelAlgClosedBase.exists_approx_of_decomposition_invariant hy.hs
  have szp_100 : ∀ y, FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.frobenius_semilinear_generation y
    have ht : FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ (y - ∑ j, c j • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ j)) = 0 := by
      apply FinitelyGeneratedRelAlgClosedBase.killing_orthogonal_of_mul_ne_one hy.hs (a := FinitelyGeneratedRelAlgClosedBase.lam δ i) (b := 1) (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hy.hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i))
      · rw [FinitelyGeneratedRelAlgClosedBase.approximation_at_one hy.hs]; exact hc
      · rw [mul_one]; exact FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i
    have hz : ∀ j, FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ j) = 0 := by
      intro j
      by_cases hj : j = FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i
      · subst hj; exact h0
      · exact FinitelyGeneratedRelAlgClosedBase.killing_orthogonal_of_mul_ne_one hy.hs (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hy.hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)) (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hy.hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j))
          (fun e => hj (FinitelyGeneratedRelAlgClosedBase.operator_matrix_comp hy e))
    have e : y = (y - ∑ j, c j • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ j)) + ∑ j, c j • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have wed_100 : FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ᵥ* scaled_mul_mem_filtration L ℂ = 0 := by
    funext k; have := szp_100 (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact FinitelyGeneratedRelAlgClosedBase.coordinates_ne_of_apply_ne (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (Matrix.eq_zero_of_vecMul_eq_zero hy.det_ne_zero_1 wed_100)

theorem FinitelyGeneratedRelAlgClosedBase.exi_106 (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    ∀ s ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱, FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) s = -FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) s := by
  intro s hs'
  have e := ad_skew_adjoint (L := L) s (FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i)) (FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)))
  rw [FinitelyGeneratedRelAlgClosedBase.scaled_adjoint_coordinates_formula hy.hs (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i) hs', FinitelyGeneratedRelAlgClosedBase.scaled_adjoint_coordinates_formula hy.hs (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart _) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have com_109 := FinitelyGeneratedRelAlgClosedBase.killing_pairing_ne_zero hy i
  have : (FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) s + FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) s) *
      (FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h com_109

end Pair

section valuation_extension_property_5
open finite_scale_index
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.conjugate_index_ne_self (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i ≠ i := by
  intro h
  obtain ⟨s, hs', eva_108⟩ := (FinitelyGeneratedRelAlgClosedBase.exists_approx_of_decomposition_invariant hy.hs).nz i
  have hne' : FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) s ≠ 0 := eva_108
  have := FinitelyGeneratedRelAlgClosedBase.exi_106 hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : Fin n → ℂ :=
  ad L ℂ (FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i)) *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i))
def FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : ℂ := FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) (FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ i)

theorem FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ k) (FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ i) = a * FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ i ∧ |a| ≤ n :=
  (FinitelyGeneratedRelAlgClosedBase.exists_approx_of_decomposition_invariant hy.hs).root_pairing_integrality hy.det_ne_zero_1 i (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) (FinitelyGeneratedRelAlgClosedBase.exi_106 hy i) (FinitelyGeneratedRelAlgClosedBase.killing_pairing_ne_zero hy i)

theorem FinitelyGeneratedRelAlgClosedBase.root_vector_mem_torus (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ i ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱 := by
  have := FinitelyGeneratedRelAlgClosedBase.bracket_mem_product_eigenspace hy.hs (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hy.hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)) (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hy.hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)))
  rw [FinitelyGeneratedRelAlgClosedBase.eigenvalue_product_eq_one hy, FinitelyGeneratedRelAlgClosedBase.approximation_at_one hy.hs] at this; exact this

theorem FinitelyGeneratedRelAlgClosedBase.paired_coefficient_eq (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) = FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ i := by
  have e : FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) = -FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ i := by
    simp only [FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish]; rw [FinitelyGeneratedRelAlgClosedBase.index_involution hy, ad_mul_vec_eq_neg_swap]
  simp only [FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients]; rw [e, map_neg, FinitelyGeneratedRelAlgClosedBase.exi_106 hy i _ (FinitelyGeneratedRelAlgClosedBase.root_vector_mem_torus hy i), neg_neg]

def FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : ℂ :=
  if i < FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i then 2 / FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ i else 1

theorem FinitelyGeneratedRelAlgClosedBase.block_ratio_mul_sup (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i * FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) * FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ i = 2 := by
  have h0 := (FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling hy i).1
  by_cases h : i < FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i
  · have h' : ¬ FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i < FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) := by rw [FinitelyGeneratedRelAlgClosedBase.index_involution hy]; exact lt_asymm h
    rw [FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le, if_pos h, FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le, if_neg h']; field_simp
  · have h' : FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i < FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) := by
      rw [FinitelyGeneratedRelAlgClosedBase.index_involution hy]; exact lt_of_le_of_ne (not_lt.1 h) (FinitelyGeneratedRelAlgClosedBase.conjugate_index_ne_self hy i)
    rw [FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le, if_neg h, FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le, if_pos h', FinitelyGeneratedRelAlgClosedBase.paired_coefficient_eq hy]; field_simp

theorem FinitelyGeneratedRelAlgClosedBase.root_pairing_ne_zero (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i ≠ 0 := by
  intro h; have := FinitelyGeneratedRelAlgClosedBase.block_ratio_mul_sup hy i; rw [h] at this; simp at this

def FinitelyGeneratedRelAlgClosedBase.z (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : Fin n → ℂ := FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i)

theorem FinitelyGeneratedRelAlgClosedBase.coordinate_mem_of_irreducible_chart (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.z L δ i ∈ FinitelyGeneratedRelAlgClosedBase.E δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) :=
  Submodule.smul_mem _ _ (FinitelyGeneratedRelAlgClosedBase.trace_product_eq_zero hy.hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i))

theorem FinitelyGeneratedRelAlgClosedBase.deriv_variable_eq_neg_sum (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    ad L ℂ (FinitelyGeneratedRelAlgClosedBase.z L δ i) *ᵥ FinitelyGeneratedRelAlgClosedBase.z L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) = (FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i * FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) • FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ i := by
  simp only [FinitelyGeneratedRelAlgClosedBase.z, FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def FinitelyGeneratedRelAlgClosedBase.A (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i j : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : ℤ := Classical.choose ((FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling hy i).2 j)

theorem FinitelyGeneratedRelAlgClosedBase.pairing_entry_bound (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i j : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) :
    FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ j) (ad L ℂ (FinitelyGeneratedRelAlgClosedBase.z L δ i) *ᵥ FinitelyGeneratedRelAlgClosedBase.z L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) = FinitelyGeneratedRelAlgClosedBase.A hy i j ∧ |FinitelyGeneratedRelAlgClosedBase.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling hy i).2 j)
  refine ⟨?_, hb⟩
  rw [FinitelyGeneratedRelAlgClosedBase.deriv_variable_eq_neg_sum, map_smul, smul_eq_mul]
  have hm := FinitelyGeneratedRelAlgClosedBase.block_ratio_mul_sup hy i
  have h0 := (FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling hy i).1
  have e' : 2 * FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ j) (FinitelyGeneratedRelAlgClosedBase.annihilate_creation_prod_of_vanish L δ i) = (FinitelyGeneratedRelAlgClosedBase.A hy i j : ℂ) * FinitelyGeneratedRelAlgClosedBase.exists_polynomial_circuit_coefficients L δ i := e
  linear_combination (FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i * FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i) / 2) * e' + ((FinitelyGeneratedRelAlgClosedBase.A hy i j : ℂ) / 2) * hm

theorem FinitelyGeneratedRelAlgClosedBase.pairing_diag_eq_two (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling hy i).2 i)
  have h0 := (FinitelyGeneratedRelAlgClosedBase.exists_bounded_integer_scaling hy i).1
  have : ((FinitelyGeneratedRelAlgClosedBase.A hy i i : ℤ) : ℂ) = 2 := by
    rw [FinitelyGeneratedRelAlgClosedBase.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def FinitelyGeneratedRelAlgClosedBase.R (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) : EquivariantProjection L (K := ℂ) (FinitelyGeneratedRelAlgClosedBase.T 𝔱) where
  m := (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card
  z := FinitelyGeneratedRelAlgClosedBase.z L δ
  π i := FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)
  α i := FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ (FinitelyGeneratedRelAlgClosedBase.lam δ i)
  polynomial_family_relation_of_det_bound := FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ
  A := FinitelyGeneratedRelAlgClosedBase.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) 1 *ᵥ y + ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (FinitelyGeneratedRelAlgClosedBase.sum_spectral_weights_eq_one (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.linearized_chart_ne_zero_of_independent δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs)] at this
        exact this.symm
      have h2 : ∑ i, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i) *ᵥ y = ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y :=
        FinitelyGeneratedRelAlgClosedBase.sum_lambda_eq_sum_spectrum (fun l => FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← FinitelyGeneratedRelAlgClosedBase.approximation_at_one hs]; exact FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hs.hsep (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs) y
    · obtain ⟨c, hc⟩ := FinitelyGeneratedRelAlgClosedBase.bracket_coordinates_smul hs (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i) (FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hs.hsep (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) y)
      rw [hc, show FinitelyGeneratedRelAlgClosedBase.z L δ i = FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (FinitelyGeneratedRelAlgClosedBase.root_pairing_ne_zero hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  proj_comp_smul_add i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (FinitelyGeneratedRelAlgClosedBase.root_pairing_ne_zero hy i) (FinitelyGeneratedRelAlgClosedBase.coordinates_ne_of_apply_ne (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)), FinitelyGeneratedRelAlgClosedBase.spectral_projection_fixes_eigenvector_1 δ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.coordinate_mem_of_irreducible_chart hy i),
      fun j hj => FinitelyGeneratedRelAlgClosedBase.spectral_projection_kills_eigenvector δ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart j) (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (fun e => hj (FinitelyGeneratedRelAlgClosedBase.lambda_injective e.symm)) (FinitelyGeneratedRelAlgClosedBase.coordinate_mem_of_irreducible_chart hy i),
      fun s h => FinitelyGeneratedRelAlgClosedBase.spectral_projection_kills_eigenvector δ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.exists_unit_scalar_local_factorization hs) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i).symm (by rw [FinitelyGeneratedRelAlgClosedBase.approximation_at_one hs]; exact h)⟩
  isolate_weight_component s h := by
    refine ⟨fun s' h' => FinitelyGeneratedRelAlgClosedBase.norm_bound_operator_action hy.hs h h', fun i => ⟨?_, FinitelyGeneratedRelAlgClosedBase.exi_106 hy i s h⟩⟩
    simp only [FinitelyGeneratedRelAlgClosedBase.z, mulVec_smul]
    rw [FinitelyGeneratedRelAlgClosedBase.scaled_adjoint_coordinates_formula hy.hs (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i) h, smul_comm]
  inj i j h := (FinitelyGeneratedRelAlgClosedBase.exists_approx_of_decomposition_invariant hy.hs).inj hy.det_ne_zero_1 i j h
  co i := ⟨by rw [FinitelyGeneratedRelAlgClosedBase.deriv_variable_eq_neg_sum]; exact Submodule.smul_mem _ _ (FinitelyGeneratedRelAlgClosedBase.root_vector_mem_torus hy i), FinitelyGeneratedRelAlgClosedBase.pairing_diag_eq_two hy i,
    fun j => FinitelyGeneratedRelAlgClosedBase.pairing_entry_bound hy i j⟩

end valuation_extension_property_5

section Maps
open finite_scale_index Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.weighted_derivative_mem_adjoin (l : ℂ) : FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l ∈ Algebra.adjoin ℂ {polynomial_differentiation_condition_1.com_124 δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ)

theorem FinitelyGeneratedRelAlgClosedBase.map_mul_vec_comp_eq_comp_mul_vec (σ : ℂ →+* ℂ) (M : transform_compatible n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem FinitelyGeneratedRelAlgClosedBase.map_complexification_eq (σ : ℂ →+* ℂ) : (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ).map σ = FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ := by
  ext i j; simp [FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection]

theorem FinitelyGeneratedRelAlgClosedBase.map_mem_eigenspace (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ FinitelyGeneratedRelAlgClosedBase.E δ l) : σ ∘ w ∈ FinitelyGeneratedRelAlgClosedBase.E δ (σ l) := by
  rw [FinitelyGeneratedRelAlgClosedBase.mem_filtered_space_iff] at hw ⊢
  rw [← FinitelyGeneratedRelAlgClosedBase.map_complexification_eq (δ := δ) σ, FinitelyGeneratedRelAlgClosedBase.map_mul_vec_comp_eq_comp_mul_vec, hw]
  funext i; simp

theorem FinitelyGeneratedRelAlgClosedBase.eq_projector_of_eigenspace_action (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (M : transform_compatible n ℂ) (h1 : ∀ v ∈ FinitelyGeneratedRelAlgClosedBase.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ≠ l → ∀ v ∈ FinitelyGeneratedRelAlgClosedBase.E δ μ, M *ᵥ v = 0) : M = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l := by
  have key : ∀ N : transform_compatible n ℂ, (∀ v ∈ FinitelyGeneratedRelAlgClosedBase.E δ l, N *ᵥ v = v) → (∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ≠ l → ∀ v ∈ FinitelyGeneratedRelAlgClosedBase.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l *ᵥ y := by
    intro N g1 symmetric_shear_conjugation y
    have hy : y = ∑ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (FinitelyGeneratedRelAlgClosedBase.sum_spectral_weights_eq_one (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.linearized_chart_ne_zero_of_independent δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => symmetric_shear_conjugation μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (FinitelyGeneratedRelAlgClosedBase.spectral_projection_mem_eigenspace δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility (hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l).map σ = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (σ l) := by
  have exists_bounded_automorphy_factor_1 : σ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ := FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ FinitelyGeneratedRelAlgClosedBase.E δ μ → σ.symm ∘ v ∈ FinitelyGeneratedRelAlgClosedBase.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun wed_100 => ⟨FinitelyGeneratedRelAlgClosedBase.map_mem_eigenspace σ.symm.toRingHom wed_100, by funext i; simp⟩
  apply FinitelyGeneratedRelAlgClosedBase.eq_projector_of_eigenspace_action hs exists_bounded_automorphy_factor_1
  · intro v wed_100
    obtain ⟨hw, e⟩ := back wed_100
    rw [σ.symm_apply_apply] at hw
    have h := FinitelyGeneratedRelAlgClosedBase.map_mul_vec_comp_eq_comp_mul_vec σ.toRingHom (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l) (σ.symm ∘ v)
    rw [FinitelyGeneratedRelAlgClosedBase.spectral_projection_fixes_eigenvector_1 δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ eva_108 v wed_100
    obtain ⟨hw, e⟩ := back wed_100
    have h2 : σ.symm μ ≠ l := fun h => eva_108 (by rw [← h, σ.apply_symm_apply])
    have h := FinitelyGeneratedRelAlgClosedBase.map_mul_vec_comp_eq_comp_mul_vec σ.toRingHom (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l) (σ.symm ∘ v)
    rw [FinitelyGeneratedRelAlgClosedBase.spectral_projection_kills_eigenvector δ hl (FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have spe_100 : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, spe_100] at h; exact h

end Maps

section indexed_field_extension_principle
open finite_scale_index Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.aeval_mem_of_integral_coeffs (S : Subring ℂ) (M : transform_compatible n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem FinitelyGeneratedRelAlgClosedBase.complexification_pow_apply (k : ℕ) (i j : Fin n) : (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem FinitelyGeneratedRelAlgClosedBase.lagrange_basis_coeff_mem (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem (K : Subfield ℂ) (hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ K) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (i j : Fin n) :
    FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l i j ∈ K :=
  FinitelyGeneratedRelAlgClosedBase.aeval_mem_of_integral_coeffs K.toSubring _ (fun k i j => by rw [FinitelyGeneratedRelAlgClosedBase.complexification_pow_apply]; exact SubfieldClass.ratCast_mem K _) _
    (FinitelyGeneratedRelAlgClosedBase.lagrange_basis_coeff_mem K hK l (hK l hl)) i j

theorem FinitelyGeneratedRelAlgClosedBase.mul_vec_mem_subfield (K : Subfield ℂ) {M : transform_compatible n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (wed_100 : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (wed_100 j)

theorem FinitelyGeneratedRelAlgClosedBase.bracket_coordinate_mem_field (K : Subfield ℂ) (hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ K) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (k : Fin n) :
    FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l k ∈ K := by
  unfold FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates; split_ifs with h
  · exact FinitelyGeneratedRelAlgClosedBase.mul_vec_mem_subfield K (FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem FinitelyGeneratedRelAlgClosedBase.ad_entry_mem_field (K : Subfield ℂ) {v : Fin n → ℂ} (wed_100 : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (wed_100 k) (intCast_mem K _)

theorem FinitelyGeneratedRelAlgClosedBase.projective_scaling_mem_field (K : Subfield ℂ) (hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ K) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling L δ l y ∈ K := by
  unfold FinitelyGeneratedRelAlgClosedBase.exists_bounded_projective_scaling; split_ifs with h
  · show (ad L ℂ y *ᵥ FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l) h.choose / FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ l h.choose ∈ K
    exact K.div_mem (FinitelyGeneratedRelAlgClosedBase.mul_vec_mem_subfield K (FinitelyGeneratedRelAlgClosedBase.ad_entry_mem_field K hy) (FinitelyGeneratedRelAlgClosedBase.bracket_coordinate_mem_field K hK hl) _) (FinitelyGeneratedRelAlgClosedBase.bracket_coordinate_mem_field K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem FinitelyGeneratedRelAlgClosedBase.coordinate_mem_field (K : Subfield ℂ) (hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ K) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) (k : Fin n) :
    FinitelyGeneratedRelAlgClosedBase.z L δ i k ∈ K := by
  have hz := fun j => FinitelyGeneratedRelAlgClosedBase.bracket_coordinate_mem_field K hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart (δ := δ) j)
  have aev_102 : FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le L δ i ∈ K := by
    unfold FinitelyGeneratedRelAlgClosedBase.scaled_from_cols_weight_le; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (FinitelyGeneratedRelAlgClosedBase.projective_scaling_mem_field K hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) (FinitelyGeneratedRelAlgClosedBase.mul_vec_mem_subfield K (FinitelyGeneratedRelAlgClosedBase.ad_entry_mem_field K (hz i)) (hz (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i))))
    · exact K.one_mem
  simp only [FinitelyGeneratedRelAlgClosedBase.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem aev_102 (hz i k)

theorem FinitelyGeneratedRelAlgClosedBase.mem_adjoin_minpoly_roots (μ : ℂ) (h : μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (FinitelyGeneratedRelAlgClosedBase.int δ), (FinitelyGeneratedRelAlgClosedBase.exists_finite_eval_expansion δ).1 h⟩)

end indexed_field_extension_principle

section h_arg_3470
open finite_scale_index Polynomial
variable {n : ℕ} {δ : transform_compatible n ℚ} {N : ℕ} {A : transform_compatible n ℤ}

theorem FinitelyGeneratedRelAlgClosedBase.integral_coeff_prod_linear_factors {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem FinitelyGeneratedRelAlgClosedBase.MultiplicativeBifiltration (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, FinitelyGeneratedRelAlgClosedBase.MultiplicativeBifiltration hA, smul_mulVec, wed_100, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := FinitelyGeneratedRelAlgClosedBase.aeval_mul_vec_eigenvector _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h height_cons_one_le_sum
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem FinitelyGeneratedRelAlgClosedBase.is_form_prod (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (FinitelyGeneratedRelAlgClosedBase.int δ)).map _
  have hc := (splits_iff_card_roots).1 (FinitelyGeneratedRelAlgClosedBase.minpoly_splits_complex δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem FinitelyGeneratedRelAlgClosedBase.prod_scaled_conjugates_eq_minpoly (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, FinitelyGeneratedRelAlgClosedBase.is_form_prod hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem FinitelyGeneratedRelAlgClosedBase.scaled_root_product_coeff_integral (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := FinitelyGeneratedRelAlgClosedBase.integral_coeff_prod_linear_factors (r := fun l => (N : ℂ) * l) (fun l hl => FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hl) k
  rw [FinitelyGeneratedRelAlgClosedBase.prod_scaled_conjugates_eq_minpoly hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem FinitelyGeneratedRelAlgClosedBase.exists_scaled_root_polynomial (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card := by
  have hl : (∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := FinitelyGeneratedRelAlgClosedBase.scaled_root_product_coeff_integral hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end h_arg_3470

section Res
open finite_scale_index Polynomial
variable {n : ℕ} {δ : transform_compatible n ℚ} {N : ℕ} {A : transform_compatible n ℤ}

theorem FinitelyGeneratedRelAlgClosedBase.scaled_polynomial_eq_linear_factor_product (δ : transform_compatible n ℚ) (N : ℕ) : ∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)) =
    (((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem FinitelyGeneratedRelAlgClosedBase.spectral_difference_product (hN : 0 < N) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [FinitelyGeneratedRelAlgClosedBase.scaled_polynomial_eq_linear_factor_product, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem FinitelyGeneratedRelAlgClosedBase.aeval_scaled_root_product_eq_zero {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) : eval ((N : ℂ) * l) (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem FinitelyGeneratedRelAlgClosedBase.shifted_factor_product_ne_zero (hN : 0 < N) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [FinitelyGeneratedRelAlgClosedBase.spectral_difference_product hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem FinitelyGeneratedRelAlgClosedBase.linear_map_bracket_condition (hu : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card := by
  rw [FinitelyGeneratedRelAlgClosedBase.spectral_difference_product hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem FinitelyGeneratedRelAlgClosedBase.derivative_scaled_root_product (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) :
    FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l
  have hb : Lagrange.basis (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [FinitelyGeneratedRelAlgClosedBase.spectral_difference_product hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, FinitelyGeneratedRelAlgClosedBase.MultiplicativeBifiltration hA]
  have hbasis : Lagrange.basis (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem FinitelyGeneratedRelAlgClosedBase.erased_root_product_entry (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  FinitelyGeneratedRelAlgClosedBase.aeval_mem_of_integral_coeffs (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (FinitelyGeneratedRelAlgClosedBase.integral_coeff_prod_linear_factors (r := fun μ => (N : ℂ) * μ) fun μ hμ => FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section h_arg_14768
open finite_scale_index Polynomial
variable {n : ℕ} {δ : transform_compatible n ℚ} {N : ℕ} {A : transform_compatible n ℤ}

theorem FinitelyGeneratedRelAlgClosedBase.exists_residue_specialization (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) ∧
      ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l i j) := by
  obtain ⟨G, hG, h_loc_19712⟩ := FinitelyGeneratedRelAlgClosedBase.exists_scaled_root_polynomial hA hN hsep
  have has_matrix_derivative_at_ratio : (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ≠ 0 := (Finset.card_pos.2 (FinitelyGeneratedRelAlgClosedBase.linearized_chart_ne_zero_of_independent δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1 := by rw [← h_loc_19712]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) h_loc_19712.le hG' (Or.inl has_matrix_derivative_at_ratio)
  have is_unit_of_matrix_base_change := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at is_unit_of_matrix_base_change
  have hlo_102 : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ((G.resultant (derivative G) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) is_unit_of_matrix_base_change
    rw [eval_add, eval_mul, eval_mul, FinitelyGeneratedRelAlgClosedBase.aeval_scaled_root_product_eq_zero hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have h_monic_17 : (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))).natDegree = (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have height_bound_prod : ((G.resultant (derivative G) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ)))) ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, h_monic_17.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))).roots = (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [FinitelyGeneratedRelAlgClosedBase.scaled_polynomial_eq_linear_factor_product, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card - 1)
  have hlo_118 : (Res : ℂ) ≠ 0 := by
    rw [height_bound_prod, Finset.prod_ne_zero_iff]; exact fun l hl => FinitelyGeneratedRelAlgClosedBase.shifted_factor_product_ne_zero hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast hlo_118), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, height_bound_prod, norm_prod, pow_mul]
    calc ∏ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, (2 * N : ℝ) ^ (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => FinitelyGeneratedRelAlgClosedBase.linear_map_bracket_condition hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have h_loc_3471 : IsIntegral ℤ ((Res : ℂ) * FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [FinitelyGeneratedRelAlgClosedBase.derivative_scaled_root_product hA hN hl, Matrix.smul_apply, smul_eq_mul, hlo_102 l hl, key _ _ _ (FinitelyGeneratedRelAlgClosedBase.shifted_factor_product_ne_zero hN hl)]
      exact hQ.mul (FinitelyGeneratedRelAlgClosedBase.erased_root_product_entry hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact h_loc_3471
    · rw [e, h, Int.cast_neg, neg_mul]; exact h_loc_3471.neg

end h_arg_14768

section GradedFractionGenerators
open finite_scale_index
variable {n : ℕ} {L : IntegralLieBracket n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.equivariant_projection_property (R : EquivariantProjection L (K := ℂ) (FinitelyGeneratedRelAlgClosedBase.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱) (hz : IntegralMatrixRealization L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have wed_100 : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.isolate_weight_component a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.proj_comp_smul_add i).1 (Submodule.disjoint_def.1 hdis _ wed_100 (hle htop))

theorem FinitelyGeneratedRelAlgClosedBase.adjoint_matrix_eq (R : EquivariantProjection L (K := ℂ) (FinitelyGeneratedRelAlgClosedBase.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.isolate_weight_component a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.isolate_weight_component a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem FinitelyGeneratedRelAlgClosedBase.star_ad_mul_vec_1 (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem FinitelyGeneratedRelAlgClosedBase.det_pairing_change_frame (hp : (scaled_mul_mem_filtration L ℚ).det ≠ 0) : (scaled_mul_mem_filtration L ℂ)⁻¹ = ((scaled_mul_mem_filtration L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : scaled_mul_mem_filtration L ℂ = (Rat.castHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℚ) := by ext i j; simp [scaled_mul_mem_filtration]
  rw [hk, show ((scaled_mul_mem_filtration L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem FinitelyGeneratedRelAlgClosedBase.transfer_invariant_valuation_predicate (R : EquivariantProjection L (K := ℂ) (FinitelyGeneratedRelAlgClosedBase.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ homogeneous_system_of_integral_extension L) (hinv : Function.Involutive R.polynomial_family_relation_of_det_bound)
    (hst : ∀ i, (R.π i).map star = R.π (R.polynomial_family_relation_of_det_bound i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱) (hz : IntegralMatrixRealization L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using FinitelyGeneratedRelAlgClosedBase.equivariant_projection_property R ha hz
  have h_mem_2284 : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [FinitelyGeneratedRelAlgClosedBase.adjoint_matrix_eq R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply ad_injective_1 hp
    rw [FinitelyGeneratedRelAlgClosedBase.star_ad_mul_vec_1, ad_neg_2, FinitelyGeneratedRelAlgClosedBase.adjoint_matrix_eq R ha]
    have e2 : ∀ i, ((k (R.polynomial_family_relation_of_det_bound i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.isolate_weight_component a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.polynomial_family_relation_of_det_bound i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.polynomial_family_relation_of_det_bound i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have dif_105 : (scaled_mul_mem_filtration L ℚ).det ≠ 0 := killing_det_ne_zero hp
    have hC : (scaled_mul_mem_filtration L ℂ).det ≠ 0 := killing_det_ne_zero hp
    have e : a = (scaled_mul_mem_filtration L ℂ)⁻¹ *ᵥ (scaled_mul_mem_filtration L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have wed_100 : ∀ q, (scaled_mul_mem_filtration L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (scaled_mul_mem_filtration L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, dot_killing_mul_vec_eq_trace_2, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (FinitelyGeneratedRelAlgClosedBase.ad_entry_mem_field K (fun m => ?_) j k) (h_mem_2284 k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine FinitelyGeneratedRelAlgClosedBase.mul_vec_mem_subfield K (fun p r => ?_) wed_100 j
    rw [FinitelyGeneratedRelAlgClosedBase.det_pairing_change_frame dif_105, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end GradedFractionGenerators

section complex_matrix_function_condition
open finite_scale_index Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem FinitelyGeneratedRelAlgClosedBase.minpoly_root_set_eq_chart (δ : transform_compatible n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) := by
  ext l; rw [Finset.mem_coe, FinitelyGeneratedRelAlgClosedBase.exists_finite_eval_expansion, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (FinitelyGeneratedRelAlgClosedBase.int δ), h⟩⟩

theorem FinitelyGeneratedRelAlgClosedBase.coordinate_degree_card_pos (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ homogeneous_system_of_integral_extension L) : 0 < (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card := by
  by_contra h0
  have hm : (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card = 0 := by omega
  have hd := FinitelyGeneratedRelAlgClosedBase.exists_approx_of_decomposition_invariant hy.hs
  have szp_100 : ∀ y, y ∈ FinitelyGeneratedRelAlgClosedBase.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.frobenius_semilinear_generation y
    have : ∑ i, c i • FinitelyGeneratedRelAlgClosedBase.adjoint_conjugate_bracket_coordinates δ (FinitelyGeneratedRelAlgClosedBase.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (FinitelyGeneratedRelAlgClosedBase.norm_bound_operator_action hy.hs (szp_100 (Pi.single ⟨0, hn⟩ 1)) (szp_100 (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (eq_zero_of_ad_eq_zero hp h1) ⟨0, hn⟩
  simp at this

theorem FinitelyGeneratedRelAlgClosedBase.eigenvalue_ne_neg_one (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : FinitelyGeneratedRelAlgClosedBase.lam δ i ≠ -1 := by
  intro h
  apply FinitelyGeneratedRelAlgClosedBase.conjugate_index_ne_self hy i
  apply FinitelyGeneratedRelAlgClosedBase.lambda_injective
  rw [FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy, h, star_neg, star_one]

theorem FinitelyGeneratedRelAlgClosedBase.lambda_im_ne_zero (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) (i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card) : (FinitelyGeneratedRelAlgClosedBase.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)
  have h2 := Complex.normSq_eq_norm_sq (FinitelyGeneratedRelAlgClosedBase.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (FinitelyGeneratedRelAlgClosedBase.lam δ i).re = 1 ∨ (FinitelyGeneratedRelAlgClosedBase.lam δ i).re = -1 := by
    have : ((FinitelyGeneratedRelAlgClosedBase.lam δ i).re - 1) * ((FinitelyGeneratedRelAlgClosedBase.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact FinitelyGeneratedRelAlgClosedBase.eigenvalue_ne_neg_one hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem FinitelyGeneratedRelAlgClosedBase.smooth_mollifier_commutator_deriv_bound (hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ homogeneous_system_of_integral_extension L) :
    Lie.complex_matrix_function_condition (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (FinitelyGeneratedRelAlgClosedBase.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ).card := ⟨0, FinitelyGeneratedRelAlgClosedBase.coordinate_degree_card_pos hy hp⟩
    exact ⟨FinitelyGeneratedRelAlgClosedBase.lam δ i, FinitelyGeneratedRelAlgClosedBase.mem_adjoin_minpoly_roots _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i), FinitelyGeneratedRelAlgClosedBase.lambda_im_ne_zero hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [FinitelyGeneratedRelAlgClosedBase.minpoly_root_set_eq_chart] at hl ⊢
        exact FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [FinitelyGeneratedRelAlgClosedBase.minpoly_root_set_eq_chart] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [FinitelyGeneratedRelAlgClosedBase.star_eq_inv_of_norm_one h1, map_inv₀]
        exact (FinitelyGeneratedRelAlgClosedBase.star_eq_inv_of_norm_one h2).symm
      exact hE ha

end complex_matrix_function_condition

section Main
open finite_scale_index Polynomial

theorem FinitelyGeneratedRelAlgClosedBase.complexification_add {n : ℕ} (u v : Fin n → ℝ) : block_mem_lie_algebra_iff (u + v) = block_mem_lie_algebra_iff u + block_mem_lie_algebra_iff v := by funext i; simp [block_mem_lie_algebra_iff]
theorem FinitelyGeneratedRelAlgClosedBase.complexification_real_smul_1 {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : block_mem_lie_algebra_iff (a • v) = (a : ℂ) • block_mem_lie_algebra_iff v := by funext i; simp [block_mem_lie_algebra_iff]

theorem FinitelyGeneratedRelAlgClosedBase.exists_base_coordinates_of_galois_stable_line {n : ℕ} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ derivation_residue_set 𝔱) : FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff x := by
  induction hx using Submodule.span_induction with
  | mem v wed_100 =>
    obtain ⟨a, ha, rfl⟩ := wed_100
    have e : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) = FinitelyGeneratedRelAlgClosedBase.intermediate_field_of_polynomial_hypotheses a := rfl
    rw [e, FinitelyGeneratedRelAlgClosedBase.field_map_mul_vec, (ht a).1 ha]
  | zero =>
    have e : block_mem_lie_algebra_iff (0 : Fin n → ℝ) = 0 := by funext i; simp [block_mem_lie_algebra_iff]
    rw [e, mulVec_zero]
  | add u v _ _ hu wed_100 => rw [FinitelyGeneratedRelAlgClosedBase.complexification_add, mulVec_add, hu, wed_100]
  | smul a v _ wed_100 => rw [FinitelyGeneratedRelAlgClosedBase.complexification_real_smul_1, mulVec_smul, wed_100]

theorem integral_polynomial_condition_34 : hypersurface_size_condition := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, center_eq_comap_1, h_arg_12750⟩, ⟨hhom, ⟨N, h_loc_24907, h_exists_127⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have det_ne_zero_1 : (scaled_mul_mem_filtration D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  obtain ⟨lie_103, dif_105, A, -, hA, -⟩ := h_exists_127
  have hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation D.L δ 𝔱 := ⟨hk, hhom.1, dif_105, h_arg_12750, center_eq_comap_1, hsep, hreg, hn⟩
  have hxp : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := FinitelyGeneratedRelAlgClosedBase.exists_base_coordinates_of_galois_stable_line h_arg_12750 hadm.2.2
  have hu : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix δ hl
    exact FinitelyGeneratedRelAlgClosedBase.eigenvalue_norm_eq_one hs x hxp hfix height_cons_one_le_sum wed_100
  have hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion D.L δ 𝔱 := ⟨hs, det_ne_zero_1, hu⟩
  obtain ⟨r, hr0, h_le_7653, h_loc_790⟩ := FinitelyGeneratedRelAlgClosedBase.exists_residue_specialization hA lie_103 hsep hn hu
  have exists_weighted_homogeneous_monic_relation : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => FinitelyGeneratedRelAlgClosedBase.mem_adjoin_minpoly_roots μ h
  have hst : ∀ i, (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map star =
      FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) := by
    intro i
    rw [show (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map star =
      (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility hs _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i),
      FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy]
    rfl
  refine ⟨FinitelyGeneratedRelAlgClosedBase.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos lie_103 hr0, FinitelyGeneratedRelAlgClosedBase.smooth_mollifier_commutator_deriv_bound hy D.mem⟩, fun i => ?_, ?_⟩, exists_weighted_homogeneous_monic_relation, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) := by exact_mod_cast h_le_7653
    have hd : (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ≤ D.n := by rw [FinitelyGeneratedRelAlgClosedBase.card_chart_eq_minpoly_degree δ hsep]; exact     exists_weighted_homogeneous_monic_relation
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨FinitelyGeneratedRelAlgClosedBase.weighted_derivative_mem_adjoin _, fun p j => ?_, fun p j => FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem _ hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j, fun j => FinitelyGeneratedRelAlgClosedBase.coordinate_mem_field _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_loc_11437 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_loc_11437.mul (h_loc_790 _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j)
    · have hσ : σ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ := by
        refine Finset.mem_erase.2 ⟨fun h => FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.toRingHom (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)
      obtain ⟨j, hj⟩ := FinitelyGeneratedRelAlgClosedBase.exists_index_of_eigenvalue hσ
      refine ⟨j, ?_⟩
      show (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map σ = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ j)
      rw [FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility hs σ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i), ← hj]
  · intro c a ha hz
    exact FinitelyGeneratedRelAlgClosedBase.transfer_invariant_valuation_predicate (FinitelyGeneratedRelAlgClosedBase.R hy) D.mem (fun i => FinitelyGeneratedRelAlgClosedBase.index_involution hy i) hst _ (fun i p j => FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem _ hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j) c a ha hz
  · intro χ hχ
    rw [FinitelyGeneratedRelAlgClosedBase.minpoly_root_set_eq_chart, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hχ)

end Main

end finite_scale_index.finitary_prime_condition
