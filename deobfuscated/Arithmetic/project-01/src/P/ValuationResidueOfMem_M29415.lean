import Mathlib
import P.NotDvdFactorsOfNotDvdMul_M75639

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425
noncomputable section

open Classical in
def residue_value {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def residue_embedding_condition {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (weierstrass_rational_function_3 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : base_field, a ∈ V → algebraMap base_field Ω a ∈ W ∧ φ (residue_value W (algebraMap base_field Ω a)) = algebraMap (weierstrass_rational_function_3 V) Ω' (valuation_submodule_element V a)

def theta_valuation_compatibility (S : DerivationEmbeddingInvariance base_field) {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι base_field, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ reduce_polynomial V P ∈ theta_relation_ideal_1 S V)

theorem valuation_residue_of_mem {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    residue_value W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [residue_value, h]

theorem residue_field_map_compatibility {σ Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (weierstrass_rational_function_3 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : residue_embedding_condition V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ base_field) (hP : ∀ m, P.coeff m ∈ V) :
    φ (residue_value W (aeval u P)) = aeval (fun i => φ (residue_value W (u i))) (reduce_polynomial V P) := by
  classical
  have hc : ∀ m, algebraMap base_field Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap base_field Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : residue_value W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact valuation_residue_of_mem W x.2
  rw [hres, reduce_polynomial, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← valuation_residue_of_mem W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [valuation_residue_of_mem W (hu i)]

theorem coeff_reduce_polynomial_4 {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field)
    (m : σ →₀ ℕ) : (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  simp only [reduce_polynomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [valuation_submodule_element, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem exists_integral_polynomial_lift_5 {σ : Type} (V : ValuationSubring base_field) (Q : MvPolynomial σ (weierstrass_rational_function_3 V)) :
    ∃ P : MvPolynomial σ base_field, (∀ m, P.coeff m ∈ V) ∧ reduce_polynomial V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [coeff_reduce_polynomial_4, coeff_map, ← hP₀, coeff_map]
    simp only [valuation_submodule_element, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem theta_reduction_residue_map (S : DerivationEmbeddingInvariance base_field) {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (h : NormalThetaReduction S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (weierstrass_rational_function_3 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : residue_embedding_condition V W φ) (u : S.ι → Ω) (hu : theta_valuation_compatibility S V W u) : (reduced_theta_ideal S V h).GeneralPosition_1 (fun i => φ (residue_value W (u i))) := by
  obtain ⟨h_loc_18684, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (residue_value W (u i))) Q = 0 ↔ Q ∈ theta_relation_ideal_1 S V := by
    intro Q
    obtain ⟨P, h_loc_4065, rfl⟩ := exists_integral_polynomial_lift_5 V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (h_loc_4065 m)).1) h_loc_18684
    rw [← hiff P h_loc_4065, ← residue_field_map_compatibility V W φ hφ u h_loc_18684 P h_loc_4065, map_eq_zero_iff φ φ.injective]
    simp only [residue_value, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q

