module
public import P.ThetaResidueMeasureData_M54921
public import P.ProjectiveProfilePiecewise_M46396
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
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D} {n : ℕ}
  {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset prime_measure_index}
  {G : Subgroup residue_coordinate_space} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → characteristic_locus → ℤ} {ε₁ δ' δ M η h_loc_230 ζ ρ : ℝ}

open Classical in
def projective_residue_finset_1 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup residue_coordinate_space) {k : ℕ} (x : Fin k → Θ × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

open Classical in
private theorem residue_bound_congr_on {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : fin_112 N d m μ = fin_112 N d' m μ := by
  unfold fin_112
  congr 1
  have hl := abs_weight_sum_sub_le N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v wed_100 => by simp [h v wed_100]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem projective_weight_congr_on {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : projective_family_weight N d m μ = projective_family_weight N d' m μ := by
  unfold projective_family_weight
  rw [Finset.sum_congr rfl fun v wed_100 => by rw [h v wed_100]]

open Classical in
private theorem fiber_profile_term_of_injective (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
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
    fun m μ => residue_bound_congr_on (exists_ad_nilpotent_eigenvector_of_row_pairings m μ)
  have hI : ∀ m μ, projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ = projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ :=
    fun m μ => projective_weight_congr_on (exists_ad_nilpotent_eigenvector_of_row_pairings m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, (1 / 2 : ℝ) * ((fin_112 (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ : ℝ) ^ 2 -
      (projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) g m μ : ℝ) ^ 2) ∂rea_101 p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in ima_100 p, ((fin_112 (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ : ℝ) ^ 2 -
      (projective_family_weight (com_125.polynomial_map_family_condition.projective_coordinate_set x) (a - c) m μ : ℝ) ^ 2) ∂rea_101 p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem product_fiber_sum_le [Nonempty Θ] (c : Θ → ℤ)
    (hat : ∀ z : ZMod p, ((Finset.univ.filter fun θ => ((c θ : ℤ) : ZMod p) = z).card : ℝ) /
      Fintype.card Θ ≤ ρ) (v : OnePoint (ZMod p)) :
    ∑ θ : Θ × G, (if (((c θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ ρ := by
  have h_lt_505 : 0 ≤ ρ := le_trans (by positivity) (hat 0)
  have hB : ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
      Fintype.card Θ ≤ ρ := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun θ : Θ =>
          (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact h_lt_505
    | coe z => simpa only [OnePoint.coe_eq_coe] using hat z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Θ, (Fintype.card G : ℝ) *
        (if (((c b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem projective_profile_piecewise (F : ThetaResidueMeasureData OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_loc_230 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if projective_tuple_condition (residue_projective_point p (sl ∘ ν) G) (padic_residue_locus p N') x then
        projective_profile_term (projective_residue_finset_1 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.parameter_nonempty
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
  have hcard : (Fintype.card (Θ × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card (Θ × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : Θ × G,
      (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have h_lt_505 : 0 ≤ ρ := le_trans (by positivity) (F.lifts.atom 0)
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : Θ × G,
      (if (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ ρ :=
    fun _ v => product_fiber_sum_le (G := G) (sl ∘ ν) F.lifts.atom v
  have key := com_125.polynomial_map_family_condition.measurable_class_weight_estimate
    (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ h_lt_505 hρ n _ _ hA hC hμ1 hd hl mul_map_div_of_fixed
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : Fin k → Θ × G,
      (if projective_tuple_condition (residue_projective_point p (sl ∘ ν) G) (padic_residue_locus p N') x then
        projective_profile_term (projective_residue_finset_1 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      (if Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        projective_pair_sum p n (com_125.polynomial_map_family_condition.projective_coordinate_set fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * rescaled_weights t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (com_125.polynomial_map_family_condition.fiber_weight_profile (fun _ : Fin k => fun m μ => t.toNNReal * transform_weight t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : projective_tuple_condition (residue_projective_point p (sl ∘ ν) G) (padic_residue_locus p N') x
    · have hinj : Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, residue_projective_point] at hab ⊢; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (fiber_profile_term_of_injective _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact com_125.Cone.FixedPairDecomposition.projective_pair_sum_nonneg (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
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

end com_125.Field.Quantitative_1.GeneralPosition_1
