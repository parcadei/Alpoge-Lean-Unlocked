import Mathlib
import P.AlgebraicRatioApproximation_M81238

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex ComplexConjugate

theorem positive_real_hermitian_form_of_pos_def {n : ℕ} (M : transform_compatible n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (wed_100 : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have h_loc_18893 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have h_loc_11392 : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have twisted_real_part_cosine_bound : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have has_fderiv_at_im_of_has_deriv_at : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
    have hswap : ∑ i, ∑ j, M i j * (b i * a j) = ∑ i, ∑ j, M i j * (a i * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hM' := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have := hM'.2 hw
      simpa using this.le
  have hpos : 0 < a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 wed_100
    by_cases hai : a = 0
    · have pri_105 : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 pri_105
      have h2 := hnn a
      simp only [star_trivial] at this
      linarith
    · have := hM'.2 hai
      have h2 := hnn b
      simp only [star_trivial] at this
      linarith
  refine ⟨_, hpos, ?_⟩
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, twisted_real_part_cosine_bound]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => h_loc_18893 i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← has_fderiv_at_im_of_has_deriv_at]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => h_loc_11392 i j

theorem prime_valuation_condition_holds : prime_valuation_condition_2 := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (block_mem_lie_algebra_iff x) with h_arg_14139
  set h_loc_8132 : transform_compatible n ℝ := -(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with h_arg_6997
  have h_loc_16921 : h_loc_8132.PosDef := hx.2
  set Q : transform_compatible n ℂ := Complex.ofRealHom.mapMatrix h_loc_8132 with h_loc_22225
  have h_cont_126 : Complex.ofRealHom.mapMatrix (scaled_mul_mem_filtration L ℝ) = scaled_mul_mem_filtration L ℂ := by
    ext i j; simp [scaled_mul_mem_filtration, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [h_arg_14139, ad, block_mem_lie_algebra_iff, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(scaled_mul_mem_filtration L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [h_loc_22225, h_arg_6997, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, h_cont_126, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(scaled_mul_mem_filtration L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * scaled_mul_mem_filtration L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * scaled_mul_mem_filtration L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * scaled_mul_mem_filtration L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(scaled_mul_mem_filtration L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have ten_101 : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : transform_compatible n ℂ →+* transform_compatible n ℂ := (starRingEnd ℂ).mapMatrix with h_loc_13171
  set exists_subst_hom_preserving_constant : transform_compatible n ℂ := s.map star with qua_113
  have hCs : C s = exists_subst_hom_preserving_constant := by ext i j; simp [h_loc_13171, qua_113, RingHom.mapMatrix_apply]
  have h_ne_zero_107 : C Q = Q := by ext i j; simp [h_loc_13171, h_loc_22225, RingHom.mapMatrix_apply]
  have h_le_3236 : ∀ M : transform_compatible n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [h_loc_13171, RingHom.mapMatrix_apply]
  have h_mem_555 : ∀ k : ℕ, (exists_subst_hom_preserving_constant ^ k)ᵀ * Q * exists_subst_hom_preserving_constant ^ k = Q := by
    intro k
    have := congrArg C (ten_101 k)
    rwa [map_mul, map_mul, h_le_3236, map_pow, hCs, h_ne_zero_107] at this
  have h_loc_17318 : exists_subst_hom_preserving_constant ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute exists_subst_hom_preserving_constant s := hc.symm
  have he : ∀ k : ℕ, (exists_subst_hom_preserving_constant ^ k)ᵀ * Q = Q * exists_subst_hom_preserving_constant ^ (k * (N - 1)) := by
    intro k
    have h1 : exists_subst_hom_preserving_constant ^ (k * N) = 1 := by rw [mul_comm, pow_mul, h_loc_17318, one_pow]
    have h2 : exists_subst_hom_preserving_constant ^ k * exists_subst_hom_preserving_constant ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (exists_subst_hom_preserving_constant ^ k)ᵀ * Q = (exists_subst_hom_preserving_constant ^ k)ᵀ * Q * (exists_subst_hom_preserving_constant ^ k * exists_subst_hom_preserving_constant ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((exists_subst_hom_preserving_constant ^ k)ᵀ * Q * exists_subst_hom_preserving_constant ^ k) * exists_subst_hom_preserving_constant ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * exists_subst_hom_preserving_constant ^ (k * (N - 1)) := by rw [h_mem_555]
  set P : transform_compatible n ℂ := exists_subst_hom_preserving_constant ^ (N - 1) * s with h_loc_20177
  have h_loc_6280 : ∀ k : ℕ, P ^ k = exists_subst_hom_preserving_constant ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [h_loc_20177, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (exists_subst_hom_preserving_constant ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [h_loc_13171, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, h_loc_6280, Matrix.mul_assoc]
  have complex_function_pairing : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v wed_100 h0
    apply wed_100
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : transform_compatible n ℂ := ∑ k ∈ Finset.range N, P ^ k with h_loc_17124
  have h_inj_104 : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v wed_100
    by_contra height_cons_one_le_sum
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [h_loc_17124, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (complex_function_pairing k v).symm
    rw [wed_100, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht h_loc_3433 using fun k => positive_real_hermitian_form_of_pos_def h_loc_8132 h_loc_16921 (s ^ k *ᵥ v) (hinj k v height_cons_one_le_sum)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => h_loc_3433 k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [h_loc_6280, hsN, Matrix.mul_one, pow_mul, h_loc_17318, one_pow]
  have h_loc_24468 : S * (P - 1) = 0 := by
    rw [h_loc_17124, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply h_inj_104
      rw [Matrix.mulVec_mulVec, h_loc_24468, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : exists_subst_hom_preserving_constant * P = exists_subst_hom_preserving_constant := by rw [hP1, Matrix.mul_one]
  rw [h_loc_20177, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, h_loc_17318, Matrix.one_mul] at this
  exact this.symm

end finite_scale_index.E7
