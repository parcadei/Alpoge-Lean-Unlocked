module
public import P.ScaledSectionFrameBound_M69198
public import P.ExistsSubmatrixLeftInverse_M13977
public import P.IntegralPresentationCoeff_M00451

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace LocalFrameFamily

variable {S : LocalFrameFamily F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)}
  {n D k m N₀ : ℕ} {f : Fin m → K}

omit [NumberField F] in
private theorem mem_of_span_range_eq_1 (commuting_matrix_polynomial_relation : Submodule.span F (Set.range f) = E) (a : Fin m) : f a ∈ E :=
  commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] in
private theorem sum_smul_mem_of_span_eq (commuting_matrix_polynomial_relation : Submodule.span F (Set.range f) = E) (x : Fin m → F) :
    ∑ a, x a • f a ∈ E :=
  Submodule.sum_mem _ fun a _ => E.smul_mem _ (mem_of_span_range_eq_1 commuting_matrix_polynomial_relation a)

private theorem integral_coordinates_of_scaled_mem (hli : LinearIndependent F f)
    (commuting_matrix_polynomial_relation : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.dis_101 E k)
    (hN : ∀ s ∈ S.dis_101 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {x : Fin m → F} (hs : ∑ a, x a • f a ∈ S.exists_ball_differentiable_scaled_chart E k l) (a : Fin m) :
    l.valuation F (N₀ * x a) ≤ 1 := by
  obtain ⟨c, hc, he⟩ := exists_bounded_frame_coefficients commuting_matrix_polynomial_relation hf hN hs
  have h0 : ∑ b, ((N₀ : F) * x b - c b) • f b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, he, sub_self]
  rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 a)]
  exact hc a

theorem independent_section_frame_bound [Finite Φ] (hE : S.BoundedSectionFrames E k n D) (hli : LinearIndependent F f)
    (commuting_matrix_polynomial_relation : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.dis_101 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.dis_101 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.number_field_extension_identity l ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).frame_monomial_coefficient k f (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, l.valuation F (n.factorial * (N₀ : F) ^ n * r ^ (n - 1) * M a e) ≤ 1 := by
  have hfE := mem_of_span_range_eq_1 commuting_matrix_polynomial_relation
  have hreg : ∀ c a, (S.frame c).plane_parametrization_condition ((S.frame c).triv k (f a)) :=
    fun c a => (hE.isBounded c _ (hfE a)).1
  obtain ⟨c₀, hc₀⟩ := S.fibers_nonempty l
  have hn : 1 ≤ n := (S.frame c₀).degree_pos_of_homogeneous_zero.trans_le (hE.degree_le c₀)
  let A : Matrix (S.number_field_extension_identity l × Frame.arithmetic_parameter_space m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).frame_monomial_coefficient k f p.2.1.1 p.2.1.2 (f b)
  have hA : LinearIndependent F A.col := by
    refine LinearIndependent.of_comp
      (LinearMap.funLeft F F fun p => ((⟨c₀, hc₀⟩ : S.number_field_extension_identity l), p)) ?_
    exact Frame.linear_independent_evaluation_matrix (hE.degree_le c₀)
      (fun a => hE.isBounded c₀ _ (hfE a)) hli fun b => Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨I, M, h_mem_252, hM⟩ := exists_submatrix_left_inverse (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, h_mem_252, fun a e => ?_⟩
  set t : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with ht
  have hmem : ∑ b, (t * M b e) • f b ∈ S.exists_ball_differentiable_scaled_chart E k l := by
    have key := scaled_section_frame_bound hE commuting_matrix_polynomial_relation hf hN₀ hN hr0 hr
      (sum_smul_mem_of_span_eq commuting_matrix_polynomial_relation fun b => M b e) ?_
    · simpa only [Finset.smul_sum, smul_smul] using key
    intro c hc γ hγ i hi
    rw [Frame.frame_coeff_sum_smul (hreg c) (hreg c)]
    have := (finite_place_le_one_iff_1 l _).1 (hM (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e)
    simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this
  have h := integral_coordinates_of_scaled_mem hli commuting_matrix_polynomial_relation hf hN hmem a
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  convert h using 2
  simp only [ht, Nat.add_sub_cancel, pow_succ]
  ring

private theorem singleton_frame_vanishing_criterion (hE : S.BoundedSectionFrames E k n D) {c : Φ} (hc : S.number_field_extension_identity l = {c})
    {W : ValuationSubring K} {y : K} {G : F[X][Y]} (hW : (S.frame c).IntegralValuationPresentation l W y G)
    (hy : (S.frame c).local_value_condition 1 y) {s : K} (hs : s ∈ E)
    (h : ∀ j < (S.frame c).residue_degree_eq_finrank_of_surjective, ∀ i ≤ D + n,
      l.valuation F (((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k s * y ^ j)).coeff i) ≤ 1) :
    s ∈ S.exists_ball_differentiable_scaled_chart E k l := by
  refine ⟨hs, fun c' hc' => ?_⟩
  have hcc : c' = c := by rw [hc] at hc'; exact hc'
  rw [hcc]
  have hb := hE.isBounded c s hs
  refine hW.mem_finite_place_subring_of_integral hb.1 fun j hj i => ?_
  by_cases hi : i ≤ D + n
  · exact h j hj i hi
  rw [coeff_eq_zero_of_natDegree_lt, map_zero]
  · exact zero_le_one
  have h1 := (hb.mul (hy.pow j)).adjoin_polynomial_degree_le
  have h2 := hE.degree_le c
  omega

theorem integral_section_basis_bound (hE : S.BoundedSectionFrames E k n D) (hli : LinearIndependent F f)
    (commuting_matrix_polynomial_relation : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.dis_101 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.dis_101 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {c : Φ} (hc : S.number_field_extension_identity l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).IntegralValuationPresentation l W y G) (hy : (S.frame c).local_value_condition 1 y) :
    ∃ (j i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ e, j e < (S.frame c).residue_degree_eq_finrank_of_surjective ∧ i e ≤ D + n) ∧
      M * (Matrix.of fun e a => ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (f a) * y ^ j e)).coeff (i e)) = 1 ∧
      ∀ a e, l.valuation F (N₀ * M a e) ≤ 1 := by
  have hfE := mem_of_span_range_eq_1 commuting_matrix_polynomial_relation
  have coefficient_linear_map_3 : ∀ (x : Fin m → F) (j i : ℕ),
      ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (∑ a, x a • f a) * y ^ j)).coeff i =
        ∑ a, x a * ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (f a) * y ^ j)).coeff i := by
    intro x j i
    rw [map_sum, Finset.sum_mul]
    simp_rw [map_smul, smul_mul_assoc]
    rw [Frame.adjoin_polynomial_sum_smul _ _ fun a _ => ((hE.isBounded c _ (hfE a)).mul (hy.pow j)).1,
      finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  let A : Matrix ((Fin (S.frame c).residue_degree_eq_finrank_of_surjective) × Fin (D + n + 1)) (Fin m) F :=
    Matrix.of fun p a => ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (f a) * y ^ (p.1 : ℕ))).coeff p.2
  have hA : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro x hx a
    by_contra hxa
    have hz : ∀ z : F, ∑ b, (z * x b) • f b ∈ S.exists_ball_differentiable_scaled_chart E k l := by
      intro z
      refine singleton_frame_vanishing_criterion hE hc hW hy (sum_smul_mem_of_span_eq commuting_matrix_polynomial_relation _) fun j hj i hi => ?_
      have h0 := congrFun hx (⟨j, hj⟩, ⟨i, by omega⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      rw [coefficient_linear_map_3]
      simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero, map_zero]
      exact zero_le_one
    obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
    have uniformizer_ne_zero_1 : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have h := integral_coordinates_of_scaled_mem hli commuting_matrix_polynomial_relation hf hN (hz ((N₀ * x a * π)⁻¹)) a
    have lie_103 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
    rw [show (N₀ : F) * ((N₀ * x a * π)⁻¹ * x a) = π⁻¹ by field_simp, map_inv₀, hπ] at h
    simp at h
  obtain ⟨I, M, h_mem_252, hM⟩ := exists_submatrix_left_inverse (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2, M, fun e => ⟨(I e).1.2, Nat.le_of_lt_succ (I e).2.2⟩, h_mem_252,
    fun a e => integral_coordinates_of_scaled_mem hli commuting_matrix_polynomial_relation hf hN
      (singleton_frame_vanishing_criterion hE hc hW hy (sum_smul_mem_of_span_eq commuting_matrix_polynomial_relation fun b => M b e) fun j hj i hi => ?_) a⟩
  rw [coefficient_linear_map_3]
  have := (finite_place_le_one_iff_1 l _).1 (hM (⟨j, hj⟩, ⟨i, by omega⟩) e)
  simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this

end LocalFrameFamily

end w_arith.scalar_extension_condition_1
