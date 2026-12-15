import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma mul_vec_eq_zero_of_sq_mul_vec_eq_zero {n : Type} [Fintype n] {H z : Matrix n n ℝ}
    (hH : H.PosDef) (hz : zᵀ * H = H * z) (v : n → ℝ) (h : z *ᵥ (z *ᵥ v) = 0) :
    z *ᵥ v = 0 := by
  by_contra eva_108
  have hpos := hH.dotProduct_mulVec_pos eva_108
  have house_zero_2 : star (z *ᵥ v) ⬝ᵥ H *ᵥ (z *ᵥ v) = 0 := by
    rw [star_trivial, mulVec_mulVec, ← hz, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, h, zero_dotProduct]
  linarith

private lemma mul_eq_zero_of_sq_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (M : Matrix n n ℝ)
    (h : z * (z * M) = 0) : z * M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply mul_vec_eq_zero_of_sq_mul_vec_eq_zero hH hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.zero_mulVec]

private lemma mul_eq_zero_of_pow_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (k : ℕ) (M : Matrix n n ℝ)
    (h : z ^ (k + 1) * M = 0) : z * M = 0 := by
  induction k generalizing M with
  | zero => simpa using h
  | succ k ih =>
    apply mul_eq_zero_of_sq_mul_eq_zero hH hz
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact h

theorem root_pairing_cases : root_pairing_trichotomy_2 := by
  intro g J L blo_104 commuting_matrix_polynomial_relation h_linIndep_16 h_loc_12790 z hz
  obtain ⟨h_mem_2075, h_lt_49⟩ := Submodule.mem_inf.mp hz
  have hanti : z * J + J * z = 0 := by simpa [pp] using h_lt_49
  have hzJ : z * J = -(J * z) := eq_neg_of_add_eq_zero_left hanti
  obtain ⟨h_le_2654, -, hH⟩ := blo_104
  have homogeneous_component_eq_self_1 : zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = (-(Matrix.J (Fin g) ℝ * J)) * z := by
    have h_loc_14034 : zᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * z) :=
      eq_neg_of_add_eq_zero_left (commuting_matrix_polynomial_relation z h_mem_2075)
    calc zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = -((zᵀ * Matrix.J (Fin g) ℝ) * J) := by
          rw [mul_neg, mul_assoc]
      _ = Matrix.J (Fin g) ℝ * (z * J) := by rw [h_loc_14034, neg_mul, neg_neg, mul_assoc]
      _ = (-(Matrix.J (Fin g) ℝ * J)) * z := by rw [hzJ, mul_neg, neg_mul, mul_assoc]
  have h_loc_5328 : ∀ m : ℕ, J * z ^ (m + 1) ∈ L := by
    intro m
    induction m with
    | zero =>
      have h_loc_2946 : J * z ^ (0 + 1) = (1 / 2 : ℝ) • (J * z - z * J) := by
        rw [hzJ, zero_add, pow_one]
        module
      rw [h_loc_2946]
      exact L.smul_mem _ (h_loc_12790 z h_mem_2075)
    | succ m ih =>
      have hright : (J * z ^ (m + 1)) * z = J * z ^ (m + 1 + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hleft : z * (J * z ^ (m + 1)) = -(J * z ^ (m + 1 + 1)) := by
        rw [← mul_assoc, hzJ, neg_mul, mul_assoc, ← pow_succ']
      have h_loc_2946 : J * z ^ (m + 1 + 1) =
          (1 / 2 : ℝ) • ((J * z ^ (m + 1)) * z - z * (J * z ^ (m + 1))) := by
        rw [hright, hleft]
        module
      rw [h_loc_2946]
      exact L.smul_mem _ (h_linIndep_16 _ ih z h_mem_2075)
  have h_loc_12343 : Commute J (z * z) := by
    show J * (z * z) = z * z * J
    rw [mul_assoc z z J, hzJ, mul_neg, ← mul_assoc z J z, hzJ, neg_mul, neg_neg, mul_assoc]
  have hodd : ∀ n : ℕ, z * (z * z) ^ (n + 1) ∈ exists_uniform_witnesses (L : Set (upper_half_plane_relation g ℝ)) := by
    intro n
    set W := (z * z) ^ (n + 1) with hW
    have h_loc_14002 : Commute J W := h_loc_12343.pow_right _
    have h_loc_23649 : Commute z W := ((Commute.refl z).mul_right (Commute.refl z)).pow_right _
    have h_mem_374 : J * W ∈ L := by
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : W = z ^ (2 * n + 1 + 1) := by
        rw [hW, ← sq, ← pow_mul]
        congr 1
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      exact h_loc_5328 _
    have h_mem_557 : J * z ∈ L := by simpa using h_loc_5328 0
    have h_loc_15793 : (J * W) * (J * z) = -(z * W) := by
      calc (J * W) * (J * z) = J * (W * J) * z := by simp only [mul_assoc]
        _ = (J * J) * (W * z) := by rw [← h_loc_14002.eq]; simp only [mul_assoc]
        _ = -(z * W) := by rw [h_le_2654, neg_one_mul, ← h_loc_23649.eq]
    have h_loc_13279 : (J * z) * (J * W) = z * W := by
      calc (J * z) * (J * W) = J * (z * J) * W := by simp only [mul_assoc]
        _ = -((J * J) * (z * W)) := by rw [hzJ]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = z * W := by rw [h_le_2654, neg_one_mul, neg_neg]
    have h_loc_24459 : z * W = (-1 / 2 : ℝ) • ((J * W) * (J * z) - (J * z) * (J * W)) := by
      rw [h_loc_15793, h_loc_13279]
      module
    rw [h_loc_24459]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J * W, h_mem_374, J * z, h_mem_557, rfl⟩)
  have exists_mvpolynomial_of_bivariate : ∀ s : Polynomial ℝ,
      z * ((z * z) * Polynomial.aeval (z * z) s) ∈ exists_uniform_witnesses (L : Set (upper_half_plane_relation g ℝ)) := by
    intro s
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (hodd i)
  have hint : IsIntegral ℝ (z * z) := IsIntegral.of_finite ℝ (z * z)
  obtain ⟨q, hpq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero hint) 0
  have tan_101 : q.coeff 0 ≠ 0 := by
    rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
    exact hq
  have stable_subspace_of_commuting_span : (z * z) ^ Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)) *
      Polynomial.aeval (z * z) q = 0 := by
    have := minpoly.aeval ℝ (z * z)
    rw [hpq] at this
    simpa using this
  set Q := Polynomial.aeval (z * z) q with h_loc_22225
  have h_loc_12673 : z * Q = 0 := by
    apply mul_eq_zero_of_pow_mul_eq_zero hH homogeneous_component_eq_self_1 (2 * Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)))
    rw [pow_succ', pow_mul, sq, mul_assoc, stable_subspace_of_commuting_span, mul_zero]
  have hQ : Q = (z * z) * Polynomial.aeval (z * z) (Polynomial.divX q) +
      algebraMap ℝ (upper_half_plane_relation g ℝ) (q.coeff 0) := by
    rw [h_loc_22225]
    nth_rewrite 1 [← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hsum : z * ((z * z) * Polynomial.aeval (z * z) (Polynomial.divX q)) =
      -(q.coeff 0 • z) := by
    rw [hQ, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h_loc_12673
    exact eq_neg_of_add_eq_zero_left h_loc_12673
  have hzeq : z = (-(q.coeff 0)⁻¹) • (z * ((z * z) *
      Polynomial.aeval (z * z) (Polynomial.divX q))) := by
    rw [hsum, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ tan_101, one_smul]
  rw [hzeq]
  exact Submodule.smul_mem _ _ (exists_mvpolynomial_of_bivariate _)

end SiegelGeometry.holds_for_admissible_forms
