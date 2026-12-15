module

public import P.AuxiliarySizeBoundsOfFinset_M59167

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace PolynomialFinsupp

open Polynomial IntermediateFieldAdjoin_2 FinitePolynomialIdentities IntermediateFieldRoots PolynomialFinset PolynomialRootSet Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

theorem valuation_witness_sum_smul {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, exists_simultaneous_valuation_witness 𝓑 Y.y (G p) := by
  simp only [exists_simultaneous_valuation_witness, map_sum, sum_mul]
  exact sum_comm

theorem homogeneous_reduction_ne_zero (p : 𝓑.sta_100 ⊕ ι) : Y.exists_bounded_homogeneous_reduction p ≠ 0 := by
  rw [reduction_eq_aeval_sub]; exact rational_eval_of_projective_valuation Y (X_sub_C_ne_zero _)

def coefficient_eval (p : 𝓑.sta_100 ⊕ ι) : P.L := P.x p 𝓑.t

def weighted_norm_mul_le (r : 𝓑.sta_100 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.sta_100 ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem aeval_support_polynomial (r : 𝓑.sta_100 ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (first_auxiliary_polynomial r.support (coefficient_eval (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => second_auxiliary_polynomial r.support (coefficient_eval (P := P)) (weighted_norm_mul_le r l)) := by
  simp only [second_auxiliary_polynomial, valuation_witness_sum_smul, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (weighted_norm_mul_le r l p) * prod_linear_factors_erase r.support (coefficient_eval (P := P)) p) =
      fun l => prod_linear_factors_erase r.support (coefficient_eval (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [weighted_norm_mul_le, map_mul]; ring
  rw [e1, witness_mul_coeff, basis_expansion_const_mul, ← linear_factor_mul_erased_product _ _ hp, map_mul, log_scale_ceiling_sq, coefficient_eval, ← reduction_eq_aeval_sub]
  change _ = _ * (_ * point_factor Y p)
  rw [Algebra.smul_def]
  field_simp [homogeneous_reduction_ne_zero Y p]

theorem sum_reduction_eq_plane_coordinate (r : 𝓑.sta_100 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • exi_110 P p) ⟨l, j⟩ = plane_curve_coordinates r.support (coefficient_eval (P := P)) (weighted_norm_mul_le r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, plane_curve_coordinates, weighted_norm_mul_le, coefficient_eval, exi_110, Med_100.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem plane_curve_coordinates_of_degree (r : 𝓑.sta_100 ⊕ ι →₀ P.L) : (r.sum fun p c => c • exi_110 P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → plane_curve_coordinates r.support (coefficient_eval (P := P)) (weighted_norm_mul_le r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [sum_reduction_eq_plane_coordinate] at this
  · intro h
    funext ⟨l, j⟩
    rw [sum_reduction_eq_plane_coordinate]
    exact h l j (by have := j.2; omega)

theorem support_polynomial_identity (r : 𝓑.sta_100 ⊕ ι →₀ P.L) : first_auxiliary_polynomial r.support (coefficient_eval (P := P)) ≠ 0 :=
  (finset_polynomial_monic _ _).ne_zero

theorem sum_bounded_reduction_eq_zero (r : 𝓑.sta_100 ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ point_subalgebra Y ↔ (r.sum fun p c => c • exi_110 P p) = 0 := by
  rw [plane_curve_coordinates_of_degree]
  set ModularBranchData := first_auxiliary_polynomial r.support (coefficient_eval (P := P))
  have exists_weighted_homogeneous_monic_relation : ModularBranchData.natDegree = r.support.card := nat_degree_prod_linear _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, h_lt_508⟩ l j hj
    refine coordinates_zero_of_aux_size _ _ _ _ ?_ j hj
    have e : exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => ModularBranchData * c l) =
        exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => Q * second_auxiliary_polynomial r.support (coefficient_eval (P := P)) (weighted_norm_mul_le r l)) := by
      rw [witness_mul_coeff, witness_mul_coeff, ← aeval_support_polynomial, ← h_lt_508]; ring
    have hl := congrFun (injective_of_linear_independent Y e) l
    have hf := (hc l).height_one_mul_of_valuation_le_one ModularBranchData
    rw [hl] at hf
    exact AuxiliarySizeBounds.auxiliary_size_bounds_cancel hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨ModularBranchData, support_polynomial_identity r, _, fun l => ?_, aeval_support_polynomial Y r⟩
    rw [exists_weighted_homogeneous_monic_relation]
    exact aux_size_of_coordinates_zero _ _ _ _ (h l)

theorem exists_scalar_of_kernel_sum_mem (r : 𝓑.sta_100 ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ generated_field_subalgebra Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ point_subalgebra Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, h_lt_508⟩ := hinf
  set ModularBranchData := first_auxiliary_polynomial r.support (coefficient_eval (P := P))
  set F := fun l => second_auxiliary_polynomial r.support (coefficient_eval (P := P)) (weighted_norm_mul_le r l)
  have exists_weighted_homogeneous_monic_relation : ModularBranchData.natDegree = r.support.card := nat_degree_prod_linear _ _
  have e : exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => ModularBranchData * c l) = exists_simultaneous_valuation_witness 𝓑 Y.y (fun l => Q * (F l + ModularBranchData * b l)) := by
    have e2 : (fun l => Q * (F l + ModularBranchData * b l)) = (fun l => Q * F l) + fun l => Q * (ModularBranchData * b l) := by
      funext l; simp [mul_add]
    rw [e2, weierstrass_operator_add, witness_mul_coeff, witness_mul_coeff, witness_mul_coeff, witness_mul_coeff, ← aeval_support_polynomial,
      ← h_lt_508, show first_auxiliary_polynomial r.support (coefficient_eval (P := P)) = ModularBranchData from rfl]
    ring
  have h_loc_15316 : ∀ l, AuxiliarySizeBounds (F l + ModularBranchData * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (injective_of_linear_independent Y e) l
    have hf := (hc l).height_one_mul_of_valuation_le_one ModularBranchData
    rw [hl] at hf
    exact AuxiliarySizeBounds.auxiliary_size_bounds_cancel hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (ModularBranchData * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (support_polynomial_identity r) hbl, exists_weighted_homogeneous_monic_relation]
    have hsum : (F l + ModularBranchData * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + ModularBranchData * b l ≠ 0 := by
      rcases auxiliary_size_bounds_of_finset r.support (coefficient_eval (P := P)) (weighted_norm_mul_le r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (support_polynomial_identity r) hbl⟩
      · have hlt : (F l).natDegree < (ModularBranchData * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases h_loc_15316 l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have analytic_polynomial_condition_of_special_linear : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (valuation_witness_const 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, analytic_polynomial_condition_of_special_linear l hl]

end PolynomialFinsupp
end Corollaries_1.Curves_1
