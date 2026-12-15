module
public import P.ThetaResidueMeasureData_M92251
public import P.InnerProductBoundAdd_M21425
public import P.MeasurableProjectiveFamilyWeight_M23927

public import P.ProjectivePairSumNonneg_M17798
public import P.OneLtAndLtPrimeOfMem_M51629

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D} {n : ℕ}
  {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset prime_measure_index}
  {G : Subgroup residue_coordinate_space} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_loc_230 ζ : ℝ}

open Classical in
def projective_residue_finset_1 (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup residue_coordinate_space) {k : ℕ} (x : Fin k → (Bool × Fin H') × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))


open Classical in
private theorem finite_residue_bound_congr {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : fin_112 N d m μ = fin_112 N d' m μ := by
  unfold fin_112
  congr 1
  have hl := abs_weight_sum_sub_le N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v wed_100 => by simp [h v wed_100]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem projective_family_weight_congr {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : projective_family_weight N d m μ = projective_family_weight N d' m μ := by
  unfold projective_family_weight
  rw [Finset.sum_congr rfl fun v wed_100 => by rw [h v wed_100]]

open Classical in
private theorem projective_term_of_injective (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    projective_profile_term (com_125.polynomial_map_family_condition.projective_coordinate_set x) t lam e om n =
      projective_pair_sum p n (com_125.polynomial_map_family_condition.projective_coordinate_set x)
        (com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * rescaled_weights t lam e om n m μ) x)
        (com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * transform_weight t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (rescaled_weights t lam e om n i ν - transform_weight t lam e om n i ν) with hg
  set a := com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * rescaled_weights t lam e om n m μ) x with ha
  set c := com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * transform_weight t lam e om n m μ) x with hc
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ m μ, ∀ v ∈ com_125.polynomial_map_family_condition.projective_coordinate_set x, g v m μ = (a - c) v m μ := by
    intro m μ v wed_100
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp wed_100
    simp only [hg, ha, hc, Pi.sub_apply, com_125.polynomial_map_family_condition.fiber_weight_profile, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, fin_112 (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ = fin_112 (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ :=
    fun m μ => finite_residue_bound_congr (exists_ad_nilpotent_eigenvector_of_row_pairings m μ)
  have hI : ∀ m μ, projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ = projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ :=
    fun m μ => projective_family_weight_congr (exists_ad_nilpotent_eigenvector_of_row_pairings m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, (1 / 2 : ℝ) * ((fin_112 (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ : ℝ) ^ 2 -
      (projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ : ℝ) ^ 2) ∂rea_101 p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in ima_100 p, ((fin_112 (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ : ℝ) ^ 2 -
      (projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ : ℝ) ^ 2) ∂rea_101 p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem projective_fiber_sum_le (h_loc_12330 : p ≤ Y + H') (h_le_8585 : H' ≤ p) (prime_measure_eq_2 : Y ≤ p) [NeZero H'] (v : OnePoint (ZMod p)) :
    ∑ θ : (Bool × Fin H') × G,
      (if (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) := by
  have hB : ((Finset.univ.filter fun b : Bool × Fin H' =>
      (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
        Fintype.card (Bool × Fin H') ≤ 1 / H' := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun b : Bool × Fin H' =>
          (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    | coe c => simpa only [OnePoint.coe_eq_coe] using coprime_plane_polynomial_conditions.residue_fiber_density_bound prime_measure_eq_2 h_loc_12330 h_le_8585 c
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Bool × Fin H', (Fintype.card G : ℝ) *
        (if (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun b : Bool × Fin H' =>
          (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card (Bool × Fin H') := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem projective_profile_piecewise [NeZero H'] (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x then
        projective_profile_term (projective_residue_finset_1 p Y H' G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 / H') := by
  classical
  have hμ1 : ∀ μ ∈ ima_100 p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(com_125.Cone.one_lt_and_lt_prime_of_mem F.hw hμ).1.le, (com_125.Cone.one_lt_and_lt_prime_of_mem F.hw hμ).2⟩
  have exc_101 : 0 ≤ t := le_trans zero_le_one F.ht
  have exists_normalized_moment_derivative : ∀ m, ∀ μ ∈ ima_100 p, ((rescaled_weights t lam e om n m μ - transform_weight t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := scaled_coefficients_eq F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (com_125.analytic_differentiability_condition_24.differential_pair_mem (cubic_splitting_height_rescale F.hyps hμ0) m hm).2
      unfold com_125.analytic_differentiability_condition_24.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : rescaled_weights t lam e om n m μ = 0 := by
        rw [(auxiliary_family_bounds F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ ima_100 p,
      (((fun (_ : Fin k) m μ => t.toNNReal * rescaled_weights t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * transform_weight t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ exc_101]
    simpa using mul_le_mul_of_nonneg_left (exists_normalized_moment_derivative m μ hμ) exc_101
  have hl : ∀ m, ∀ μ ∈ ima_100 p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * rescaled_weights t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * transform_weight t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.log_node_product_eq_sum]; simp
  have mul_map_div_of_fixed : lam ≤ 2 * p := by
    rw [F.hyps.log_node_product_eq_sum]
    have := F.prime_condition_of_integral_matrix
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * rescaled_weights t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((auxiliary_family_bounds F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * transform_weight t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((auxiliary_family_bounds F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card ((Bool × Fin H') × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card ((Bool × Fin H') × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : (Bool × Fin H') × G,
      (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have h_loc_12330 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := F.measure_bound_1; have := F.hζ; have h0 : (0 : ℝ) ≤ H' := Nat.cast_nonneg H'
      nlinarith
    exact_mod_cast h1
  have h_le_8585 : H' ≤ p := by have := F.prime_measure_eq; omega
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : (Bool × Fin H') × G,
      (if (fun (_ : Fin k) (θ : (Bool × Fin H') × G) =>
          (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : (Bool × Fin H') × G) =>
          (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) :=
    fun i v => projective_fiber_sum_le h_loc_12330 h_le_8585 F.prime_measure_eq_2 v
  have key := com_125.polynomial_map_family_condition.measurable_class_weight_estimate
    (fun (_ : Fin k) (θ : (Bool × Fin H') × G) => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹)
    hπ (by positivity) hρ n _ _ hA hC hμ1 hd hl mul_map_div_of_fixed
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : Fin k → (Bool × Fin H') × G,
      (if projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x then projective_profile_term (projective_residue_finset_1 p Y H' G x) t lam e om n
        else 0) ≤
      (if Function.Injective (fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        projective_pair_sum p n (com_125.polynomial_map_family_condition.projective_coordinate_set fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * rescaled_weights t lam e om n m μ)
            fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * transform_weight t lam e om n m μ)
            fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : projective_tuple_condition (residue_projective_point p Y H' G) (padic_residue_locus p H' k) x
    · have hinj : Function.Injective (fun j => (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, residue_projective_point]; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (projective_term_of_injective _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact com_125.Cone.FixedPairDecomposition.projective_pair_sum_nonneg (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → (Bool × Fin H') × G) → ℝ, (𝔼 x : Fin k → (Bool × Fin H') × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (exists_ad_nilpotent_eigenvector_of_row_pairings x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end com_125
