module
public import P.FrameCoeffSumSmul_M70934
public import P.MemFinitePlaceSubringOfRelation_M32122
public import P.ResiduePowerCoeffBound_M23825

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace LocalFrameFamily

variable {S : LocalFrameFamily F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem finite_place_valuation_nat_cast_le_one (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem factorial_smul_mem_frame (hE : S.BoundedSectionFrames E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.exists_ball_differentiable_scaled_chart E k l := by
  refine mem_place_ideal_iff.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.mem_finite_place_subring_of_relation (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.polynomial_of_adjoin_smul (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (finite_place_valuation_nat_cast_le_one _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem frame_norm_le_coeff_bound [Finite Φ] (hE : S.BoundedSectionFrames E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := exists_frame_realizing_norm (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.linear_size_le_degree_bound (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem frame_coeff_valuation_bound {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.exists_ball_differentiable_scaled_chart E k l) {c : Φ}
    (hc : c ∈ S.number_field_extension_identity l) {s : K} (hs : s ∈ S.exists_ball_differentiable_scaled_chart E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).frame_monomial_coefficient k b γ i s) ≤ 1 := by
  classical
  have aev_102 := (mem_place_ideal_iff.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).finite_place_subring l := fun a => by
    rw [← map_smul]; exact (mem_place_ideal_iff.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).finite_place_subring l :=
    mul_mem aev_102 (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.frame_monomial_coefficient, hxw, Frame.polynomial_of_adjoin_smul (Frame.plane_parametrization_of_mem_place_subring hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (finite_place_valuation_nat_cast_le_one _) _) (Frame.integral_polynomial_of_mem_finite_place hxi i)

theorem frame_valuation_of_mem_subspace [Finite Φ] (hE : S.BoundedSectionFrames E k n D) (hB : n * D ≤ B) (h_loc_16184 : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.dedekind_extension_identity v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).frame_monomial_coefficient k b γ i s) ≤ degree_constant_1 B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have noe_100 : ∀ a, (S.frame c).local_value_condition D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (h_loc_16184 a)
  have hu : (S.frame c).local_value_condition B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.local_value_prod_pow noe_100 γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have height_bound_prod : (S.frame c).valued_linear_size v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.valued_linear_size_prod_le _ _).trans ?_
    calc ∏ a, (S.frame c).valued_linear_size v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.valued_linear_size_nonneg _) fun a _ => ?_
          rw [Frame.valued_linear_size_pow]
          exact pow_le_pow_left₀ (Frame.valued_linear_size_nonneg _) ((frame_size_le_norm hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).valued_linear_size v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.valued_linear_size_mul_le _ _).trans
      (mul_le_mul (frame_size_le_norm hc s) height_bound_prod (Frame.valued_linear_size_nonneg _) (place_norm_nonneg s))
  have h0 : 0 ≤ degree_constant_1 B := zero_le_one.trans (one_le_degree_constant B)
  have exists_weighted_homogeneous_monic_relation : ((S.frame c).residue_degree_eq_finrank_of_surjective : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.valued_linear_size_bound_1 i).trans ?_
  calc degree_constant_1 B * (S.frame c).residue_degree_eq_finrank_of_surjective * (S.frame c).valued_linear_size v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ degree_constant_1 B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation h0) hsup (Frame.valued_linear_size_nonneg _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end LocalFrameFamily

end w_arith.scalar_extension_condition_1
