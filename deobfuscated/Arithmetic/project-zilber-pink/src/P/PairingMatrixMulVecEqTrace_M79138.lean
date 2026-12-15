import Mathlib
import P.WittCoordinateLift_M25747

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem trace_mul_int_cast (R : Type) [CommRing R] (i j : Fin n) :
    trace ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) =
      (((L.c i * L.c j).trace : ℤ) : R) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem pairing_matrix_mul_vec_eq_trace (R : Type) [CommRing R] (x : complex_coordinate_condition n R) (k : Fin n) :
    (scaled_mul_mem_filtration L R *ᵥ x) k = trace ((L.c k).map (Int.cast : ℤ → R) * ad L R x) := by
  have : ad L R x = ∑ j, x j • (L.c j).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.mul_sum, Matrix.trace_sum]
  simp only [mulVec, dotProduct, scaled_mul_mem_filtration, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul, trace_mul_int_cast, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem killing_pairing_eq_trace_ad_mul (R : Type) [CommRing R] (x y : complex_coordinate_condition n R) :
    x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ y = trace (ad L R x * ad L R y) := by
  have : ad L R x = ∑ k, x k • (L.c k).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, pairing_matrix_mul_vec_eq_trace, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem pairing_matrix_eq_int_cast (R : Type) [CommRing R] : scaled_mul_mem_filtration L R = (scaled_mul_mem_filtration L ℤ).map (Int.castRingHom R) := by
  ext i j; simp [scaled_mul_mem_filtration]

theorem det_ne_zero_of_integral_system (J : complex_coordinate_condition n ℝ) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) : (scaled_mul_mem_filtration L ℤ).det ≠ 0 := by
  intro h0
  have h1 : (scaled_mul_mem_filtration L ℝ).det = 0 := by
    rw [pairing_matrix_eq_int_cast, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 := blo_104.2.det_pos
  rw [det_neg, det_mul, h1] at h2
  simp at h2

theorem killing_det_complex_cast (hdk : (scaled_mul_mem_filtration L ℤ).det ≠ 0) : (scaled_mul_mem_filtration L ℂ).det = ((scaled_mul_mem_filtration L ℤ).det : ℂ) := by
  rw [pairing_matrix_eq_int_cast, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp

theorem eq_zero_of_ad_eq_zero_1 (hdk : (scaled_mul_mem_filtration L ℤ).det ≠ 0) (x : complex_coordinate_condition n ℂ) (hx : ad L ℂ x = 0) : x = 0 := by
  have hk : (scaled_mul_mem_filtration L ℂ).det ≠ 0 := by rw [killing_det_complex_cast L hdk]; exact_mod_cast hdk
  apply Matrix.eq_zero_of_mulVec_eq_zero hk
  funext k; simp [pairing_matrix_mul_vec_eq_trace, hx]

def coordinate_matrix_map_5 (R : Type) [CommRing R] : complex_coordinate_condition n R →ₗ[R] transform_compatible n R where
  toFun := ad L R
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [ad, Finset.smul_sum, smul_smul]

theorem adjugate_killing_mul_vec_identity (x : complex_coordinate_condition n ℂ) :
    ((scaled_mul_mem_filtration L ℤ).det : ℂ) • x = ((scaled_mul_mem_filtration L ℤ).adjugate.map (Int.castRingHom ℂ)) *ᵥ (scaled_mul_mem_filtration L ℂ *ᵥ x) := by
  have h1 : ((scaled_mul_mem_filtration L ℤ).adjugate.map (Int.castRingHom ℂ)) * scaled_mul_mem_filtration L ℂ = ((scaled_mul_mem_filtration L ℤ).det : ℂ) • (1 : transform_compatible n ℂ) := by
    rw [pairing_matrix_eq_int_cast L ℂ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      Matrix.adjugate_mul, ← RingHom.map_det]; simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

end

theorem idempotent_mul_aeval_spectral_sum {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → transform_compatible n ℂ}
    (he : CompleteOrthogonalIdempotents e) (t : ι → ℂ) (χ : ι) (q : Polynomial ℤ) :
    e χ * Polynomial.aeval (∑ ψ, t ψ • e ψ) q = Polynomial.aeval (t χ) q • e χ := by
  have hA : e χ * (∑ ψ, t ψ • e ψ) = t χ • e χ := by
    simp [Finset.mul_sum, mul_smul_comm, he.toOrthogonalIdempotents.mul_eq]
  induction q using Polynomial.induction_on with
  | C a =>
    have h1 : Polynomial.aeval (∑ ψ, t ψ • e ψ) (Polynomial.C a) = (a : transform_compatible n ℂ) := by simp
    have h2 : Polynomial.aeval (t χ) (Polynomial.C a) = (a : ℂ) := by simp
    rw [h1, h2, ← zsmul_eq_mul', Int.cast_smul_eq_zsmul]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, add_smul]
  | monomial m a ih =>
    have e1 : Polynomial.C a * Polynomial.X ^ (m + 1) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e1, map_mul (Polynomial.aeval (∑ ψ, t ψ • e ψ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval (t χ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X, ← mul_assoc, ih, Polynomial.aeval_X, Polynomial.aeval_X, smul_mul_assoc, hA, smul_smul]

theorem integral_matrix_expansion {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → transform_compatible n ℂ}
    (he : CompleteOrthogonalIdempotents e) (c : ℕ) (A : transform_compatible n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range e))
    (int_109 : IntegralMatrixRealization c A) : ∃ a : ι → ℤ, A = ∑ χ, (a χ : ℂ) • e χ ∧ ∀ χ, |a χ| ≤ c := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  unfold IntegralMatrixRealization at int_109
  have key : ∀ χ, ∃ a : ℤ, |a| ≤ c ∧ t χ • e χ = (a : ℂ) • e χ := by
    intro χ
    by_cases h0 : e χ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have h1 := idempotent_mul_aeval_spectral_sum he t χ (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i))
    rw [int_109, mul_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at h1
      obtain ⟨i, hi, mul_vec_mem_kernel⟩ := Finset.prod_eq_zero_iff.1 h1
      exact ⟨i, abs_le.2 (Finset.mem_Icc.1 hi), by rw [sub_eq_zero.1 mul_vec_mem_kernel]⟩
    · exact absurd h1 h0
  choose a ha using key
  exact ⟨a, Finset.sum_congr rfl fun χ _ => (ha χ).2, fun χ => (ha χ).1⟩

theorem exists_nat_trace_of_idempotent_1 {n : ℕ} {e : transform_compatible n ℂ} (h : IsIdempotentElem e) :
    ∃ r : ℕ, trace e = r ∧ (r = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), ?_, fun h0 => ?_⟩
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  · rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.map_eq_zero_iff.1 h0

theorem exists_int_of_padic_norms_le_one (q : ℚ) (h : ∀ (l : ℕ) [Fact l.Prime], padicNorm l q ≤ 1) : ∃ z : ℤ, q = z := by
  by_contra hq
  have hd : q.den ≠ 1 := fun h1 => hq ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
  obtain ⟨l, hl, h_diff_61⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hl
  have h2 : padicNorm l (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    calc padicNorm l q * padicNorm l (q.den : ℚ) ≤ 1 * padicNorm l (q.den : ℚ) :=
          mul_le_mul_of_nonneg_right (h l) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact (padicNorm.nat_lt_one_iff _).2 h_diff_61
  have h3 := (padicNorm.int_lt_one_iff _).1 h2
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 h3
  exact hl.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) h_diff_61)

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem ad_weight_decomposition_trace_formula {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {e : ι → transform_compatible n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (w : κ → complex_coordinate_condition n ℂ) (a : κ → ι → ℤ) (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) (i j : κ) :
    w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j = ((∑ χ, a i χ * a j χ * (r χ : ℤ) : ℤ) : ℂ) := by
  have hmul : ∀ χ ψ, trace (e χ * e ψ) = if χ = ψ then (r χ : ℂ) else 0 := by
    intro χ ψ; rw [he.toOrthogonalIdempotents.mul_eq]; split_ifs <;> simp [hr]
  rw [killing_pairing_eq_trace_ad_mul, ha, ha, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hmul, smul_eq_mul]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem sum_idempotent_ranks_eq_dimension {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → transform_compatible n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ) : ∑ χ, r χ = n := by
  have : ((∑ χ, r χ : ℕ) : ℂ) = n := by
    push_cast; simp_rw [← hr]; rw [← Matrix.trace_sum, he.complete, Matrix.trace_one]; simp
  exact_mod_cast this

theorem weighted_inner_product_abs_bound {ι κ : Type} [Fintype ι] [DecidableEq ι] {e : ι → transform_compatible n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (c : ℕ) (a : κ → ι → ℤ) (hac : ∀ i χ, |a i χ| ≤ c) (i j : κ) :
    |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ((c ^ 2 * n : ℕ) : ℤ) := by
  calc |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ∑ χ, |a i χ * a j χ * (r χ : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ χ, (c : ℤ) ^ 2 * (r χ : ℤ) := Finset.sum_le_sum fun χ _ => by
        rw [abs_mul, abs_mul, Nat.abs_cast, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hac i χ) (hac j χ) (abs_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((c ^ 2 * n : ℕ) : ℤ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_idempotent_ranks_eq_dimension he r hr]; push_cast; ring

theorem weight_independence_of_linear_independent (hdk : (scaled_mul_mem_filtration L ℤ).det ≠ 0) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → transform_compatible n ℂ} (r : ι → ℕ) (hr0 : ∀ χ, r χ = 0 → e χ = 0)
    (w : κ → complex_coordinate_condition n ℂ) (hw : LinearIndependent ℂ w) (a : κ → ι → ℤ)
    (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) :
    (Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ)).det ≠ 0 := by
  intro h0
  set G := Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ) with hG
  have hq : (G.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsq : ∑ χ, (r χ : ℚ) * (∑ i, v i * a i χ) ^ 2 = 0 := by
    have h1 : v ⬝ᵥ (G.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by rw [wed_100, dotProduct_zero]
    rw [← h1]
    simp only [dotProduct, mulVec, Matrix.map_apply, hG, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul,
      eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).1 hsq
  have eventually_det_norm_controls_sum : ad L ℂ (∑ i, (v i : ℂ) • w i) = 0 := by
    have h2 : ad L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad L ℂ (w i) := by
      change coordinate_matrix_map_5 L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • coordinate_matrix_map_5 L ℂ (w i)
      rw [map_sum]; simp only [map_smul]
    rw [h2]
    simp only [ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← Finset.sum_smul]
    rcases mul_eq_zero.1 (hz χ (Finset.mem_univ _)) with h3 | h3
    · rw [hr0 χ (by exact_mod_cast h3), smul_zero]
    · have h4 : (∑ i, (v i : ℂ) * (a i χ : ℂ)) = ((∑ i, v i * a i χ : ℚ) : ℂ) := by push_cast; rfl
      rw [h4, pow_eq_zero_iff (by norm_num) |>.1 h3, Rat.cast_zero, zero_smul]
  have h5 := Fintype.linearIndependent_iff.1 hw (fun i => (v i : ℂ)) (eq_zero_of_ad_eq_zero_1 L hdk _ eventually_det_norm_controls_sum)
  exact height_cons_one_le_sum (funext fun i => by exact_mod_cast h5 i)

theorem exists_orthogonal_projection (V : RootCorootAxioms n) (hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x = 0) → v = 0) (a : complex_coordinate_condition n ℚ) :
    ∃ p ∈ V, ∀ x ∈ V, (a - p) ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x = 0 := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun v x : V => (v : complex_coordinate_condition n ℚ) ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ (x : complex_coordinate_condition n ℚ))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add]) (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v wed_100
    exact (Submodule.coe_eq_zero).1 (hnd v v.2 fun x hx => by simpa [B] using LinearMap.congr_fun wed_100 ⟨x, hx⟩)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  let φ : Module.Dual ℚ V :=
    { toFun := fun x => a ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ (x : complex_coordinate_condition n ℚ)
      map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
  simp only [B, φ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [sub_dotProduct, h1, sub_self]

theorem rat_killing_pairing_complex_cast (u x : complex_coordinate_condition n ℚ) :
    block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = ((u ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x : ℚ) : ℂ) := by
  simp [dotProduct, mulVec, scaled_mul_mem_filtration, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]

theorem killing_pairing_vanishes (V : RootCorootAxioms n) (u : complex_coordinate_condition n ℚ) (hu : ∀ x ∈ V, u ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x = 0) :
    ∀ z ∈ exists_uniform_bound_of_small_sq_integral V, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ z = 0 := by
  intro z hz
  unfold exists_uniform_bound_of_small_sq_integral at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [rat_killing_pairing_complex_cast, hu x hx, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul s x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem gram_determinant_expansion {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → complex_coordinate_condition n ℂ) (u : complex_coordinate_condition n ℂ)
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    (Matrix.of fun i j => w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j).det • u =
      ∑ j, (((Matrix.of fun i j => w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j)ᵀ).adjugate *ᵥ
        fun i => u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w i) j • w j := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
  set G := Matrix.of fun i j => w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j with hG
  have hg : (fun i => (∑ j, s j • w j) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w i) = Gᵀ *ᵥ s := by
    funext i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hG, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.smul_sum]
  simp [smul_smul]

end

def lie_bracket_bound {n : ℕ} (L : IntegralLieBracket n) (c : ℕ) : ℕ := n.factorial * (c ^ 2 * n + 1) ^ n * (scaled_mul_mem_filtration L ℤ).det.natAbs

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem rational_subspace_pairing_bound (hdk : (scaled_mul_mem_filtration L ℤ).det ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : κ → complex_coordinate_condition n ℂ) (local_subgroup_bound : Matrix κ κ ℤ)
    (hG : (Matrix.of fun i j => w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j) = local_subgroup_bound.map (Int.castRingHom ℂ))
    (V : RootCorootAxioms n) (h_loc_19083 : Submodule.span ℂ (Set.range w) = exists_uniform_bound_of_small_sq_integral V) (hwV : ∀ i, w i ∈ exists_uniform_bound_of_small_sq_integral V)
    (c : ℕ) (h_loc_10036 : ∀ i, IntegralMatrixRealization c (ad L ℂ (w i))) (b : ℕ) (O : ValuationSubring ℂ) (e : Fin n → transform_compatible n ℂ)
    (he : CompleteOrthogonalIdempotents e) (h_mem_1483 : ∀ χ, complex_matrix_condition_9 O ((b : ℂ) • e χ))
    (commuting_matrix_polynomial_relation : ∀ s ∈ exists_uniform_bound_of_small_sq_integral V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (a0 : complex_coordinate_condition n ℤ) (p : complex_coordinate_condition n ℚ) (hpV : p ∈ V) (hp : ∀ x ∈ V, (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a0 - p) ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x = 0) (k : Fin n) :
    ((((local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) ∈ O := by
  choose a ha _ using fun i => integral_matrix_expansion he c _ (commuting_matrix_polynomial_relation _ (hwV i)) (h_loc_10036 i)
  have h_loc_3185 : ∀ i r s, (b : ℂ) * ad L ℂ (w i) r s ∈ O := by
    intro i r s
    rw [ha i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun χ _ => ?_
    have h1 := h_mem_1483 χ r s
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) h1
  have h_loc_6529 : ∀ i m, (b : ℂ) * (scaled_mul_mem_filtration L ℂ *ᵥ w i) m ∈ O := by
    intro i m
    rw [pairing_matrix_mul_vec_eq_trace]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun r _ => sum_mem fun s _ => ?_
    rw [mul_left_comm]
    exact mul_mem (by simp only [Matrix.map_apply]; exact intCast_mem _ _) (h_loc_3185 i s r)
  have h_loc_8144 : ∀ i m, ((b : ℂ) * (scaled_mul_mem_filtration L ℤ).det) * w i m ∈ O := by
    intro i m
    have h1 := congr_fun (adjugate_killing_mul_vec_identity L (w i)) m
    set kw := scaled_mul_mem_filtration L ℂ *ᵥ w i with h_le_3285
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) (h_loc_6529 i t)
  have hu : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field p) ∈ Submodule.span ℂ (Set.range w) := by
    rw [h_loc_19083]; exact Submodule.subset_span ⟨p, hpV, rfl⟩
  have h1 := gram_determinant_expansion L w (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field p)) hu
  have dif_105 : (local_subgroup_bound.map (Int.castRingHom ℂ)).det = (local_subgroup_bound.det : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj : ((local_subgroup_bound.map (Int.castRingHom ℂ))ᵀ).adjugate = (local_subgroup_boundᵀ.adjugate).map (Int.castRingHom ℂ) := by
    rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [hG, dif_105, hadj] at h1
  set g := fun i => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field p) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w i with h_arg_11927
  have h_mem_2452 : ∀ i, (b : ℂ) * g i ∈ O := by
    intro i
    have h1 := killing_pairing_vanishes L V (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a0 - p) hp (w i) (hwV i)
    have h2 : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a0 - p)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a0)) - block_mem_lie_algebra_iff (cartier_operator_of_perfect_field p) := by funext m; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
    rw [h2, sub_dotProduct, sub_eq_zero] at h1
    simp only [h_arg_11927]
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    have h3 : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a0)) m = (a0 m : ℂ) := by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    rw [h3, mul_left_comm]
    exact mul_mem (intCast_mem _ _) (h_loc_6529 i m)
  have h2 := congr_fun h1 k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h2
  have hp' : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field p) k = (p k : ℂ) := by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
  rw [hp'] at h2
  have h3 : ((((local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) =
      ∑ j, ∑ i, ((local_subgroup_boundᵀ.adjugate j i : ℤ) : ℂ) * ((b : ℂ) * g i) * (((b : ℂ) * (scaled_mul_mem_filtration L ℤ).det) * w j k) := by
    calc _ = ((scaled_mul_mem_filtration L ℤ).det : ℂ) * (b : ℂ) ^ 2 * ((local_subgroup_bound.det : ℂ) * (p k : ℂ)) := by
          clear * -
          generalize local_subgroup_bound.det = x
          generalize (scaled_mul_mem_filtration L ℤ).det = y
          push_cast
          ring
      _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [h3]
  exact sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (h_mem_2452 i)) (h_loc_8144 j k)

theorem rational_cast_square_product (x : ℤ) (b b' : ℕ) :
    (((x * x).natAbs * b ^ 2 * b' ^ 2 : ℕ) : ℚ) = ((x * (b : ℤ) ^ 2 : ℤ) : ℚ) * ((x * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
  have h := Int.natAbs_of_nonneg (mul_self_nonneg x)
  have h2 : (((x * x).natAbs : ℕ) : ℚ) = (x : ℚ) * x := by
    rw [← Int.cast_natCast, h]; push_cast; ring
  push_cast; rw [h2]; ring

theorem uniform_lie_bound_of_prime_bounds (hdk : (scaled_mul_mem_filtration L ℤ).det ≠ 0) (V : RootCorootAxioms n) (c : ℕ)
    (hV : exists_uniform_bound_of_small_sq_integral V ≤ Submodule.span ℂ {z | z ∈ exists_uniform_bound_of_small_sq_integral V ∧ IntegralMatrixRealization c (ad L ℂ z)}) (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hl : ∀ (l : ℕ) [Fact l.Prime], ∃ b, (b = b₁ ∨ b = b₂) ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin n → transform_compatible n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, complex_matrix_condition_9 O ((b : ℂ) • e χ)) ∧ ∀ s ∈ exists_uniform_bound_of_small_sq_integral V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ lie_bracket_bound L c ^ 2 * b₁ ^ 2 * b₂ ^ 2 ∧ ∀ a, ∃ b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ V ∧
      ∀ x ∈ V, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x = 0 := by
  classical
  obtain ⟨B, hBt, h_arg_9317, h_linIndep_55⟩ := exists_linearIndependent ℂ {z | z ∈ exists_uniform_bound_of_small_sq_integral V ∧ IntegralMatrixRealization c (ad L ℂ z)}
  have h_loc_16392 : Submodule.span ℂ B = exists_uniform_bound_of_small_sq_integral V := by
    rw [h_arg_9317]; exact le_antisymm (Submodule.span_le.2 fun z hz => hz.1) hV
  haveI : Fintype B := h_linIndep_55.setFinite.fintype
  let w : B → complex_coordinate_condition n ℂ := Subtype.val
  have h_loc_19083 : Submodule.span ℂ (Set.range w) = exists_uniform_bound_of_small_sq_integral V := by rw [Subtype.range_coe]; exact h_loc_16392
  have hwV : ∀ i, w i ∈ exists_uniform_bound_of_small_sq_integral V := fun i => (hBt i.2).1
  have h_loc_10036 : ∀ i, IntegralMatrixRealization c (ad L ℂ (w i)) := fun i => (hBt i.2).2
  have hcard : Fintype.card B ≤ n := by simpa using h_linIndep_55.fintype_card_le_finrank
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, e0, he0, -, h_ne_zero_1224⟩ := hl 2
  choose a0 ha0 h_loc_7322 using fun i => integral_matrix_expansion he0 c _ (h_ne_zero_1224 _ (hwV i)) (h_loc_10036 i)
  choose r hr hr0 using fun χ => exists_nat_trace_of_idempotent_1 (he0.idem χ)
  set local_subgroup_bound : Matrix B B ℤ := Matrix.of fun i j => ∑ χ, a0 i χ * a0 j χ * (r χ : ℤ) with h_loc_3456
  have hG : (Matrix.of fun i j => w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j) = local_subgroup_bound.map (Int.castRingHom ℂ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, h_loc_3456, eq_intCast]; exact ad_weight_decomposition_trace_formula L he0 r hr w a0 ha0 i j
  have h_le_3674 : local_subgroup_bound.det ≠ 0 := weight_independence_of_linear_independent L hdk r hr0 w h_linIndep_55 a0 ha0
  have hlo_167 : local_subgroup_bound.det.natAbs ≤ n.factorial * (c ^ 2 * n + 1) ^ n := by
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := local_subgroup_bound) (x := ((c ^ 2 * n : ℕ) : ℤ))
      fun i j => weighted_inner_product_abs_bound he0 r hr c a0 h_loc_7322 i j
    have h2 : (Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B ≤ n.factorial * (c ^ 2 * n + 1) ^ n :=
      Nat.mul_le_mul (Nat.factorial_le hcard)
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    have h3 : (local_subgroup_bound.det.natAbs : ℤ) ≤ ((Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B : ℕ) := by
      rw [Int.natCast_natAbs]; simpa [nsmul_eq_mul] using h1
    exact Int.ofNat_le.1 (h3.trans (Int.ofNat_le.2 h2))
  have h_loc_14991 : (Matrix.of fun i j => w i ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w j).det = (local_subgroup_bound.det : ℂ) := by
    rw [hG, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ x = 0) → v = 0 := by
    intro v wed_100 hvx
    have hu : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) ∈ Submodule.span ℂ (Set.range w) := by
      rw [h_loc_19083]; exact Submodule.subset_span ⟨v, wed_100, rfl⟩
    have h1 := gram_determinant_expansion L w (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)) hu
    have hz : (fun i => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ w i) = 0 := funext fun i => killing_pairing_vanishes L V v hvx _ (hwV i)
    rw [hz, mulVec_zero, h_loc_14991] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_eq_zero, Int.cast_eq_zero, h_le_3674, false_or] at h1
    funext m
    have := congr_fun h1 m
    simpa [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field] using this
  have hx0 : local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det ≠ 0 := mul_ne_zero h_le_3674 hdk
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det * (local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det)).natAbs * b₁ ^ 2 * b₂ ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, fun a => ?_⟩
  · have : 0 < (local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det * (local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det)).natAbs := Int.natAbs_pos.2 (mul_ne_zero hx0 hx0)
    rw [hN]; positivity
  · rw [hN]; unfold lie_bracket_bound
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc _ = (local_subgroup_bound.det.natAbs * (scaled_mul_mem_filtration L ℤ).det.natAbs) ^ 2 * b₁ ^ 2 * b₂ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨p, hpV, hp⟩ := exists_orthogonal_projection L V hnd (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)
    have h_loc_21562 : ∀ k, ∃ z : ℤ, (N : ℚ) * p k = z := by
      intro k
      apply exists_int_of_padic_norms_le_one
      intro l _
      obtain ⟨b, hb, O, hO, e, he, h_mem_1483, commuting_matrix_polynomial_relation⟩ := hl l
      have h1 := hO _ (rational_subspace_pairing_bound L hdk w local_subgroup_bound hG V h_loc_19083 hwV c h_loc_10036 b O e he h_mem_1483 commuting_matrix_polynomial_relation a p hpV hp k)
      have h2 : ∃ b' : ℕ, (N : ℚ) = ((local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) *
          ((local_subgroup_bound.det * (scaled_mul_mem_filtration L ℤ).det * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [hN]
        rcases hb with rfl | rfl
        · exact ⟨b₂, rational_cast_square_product _ _ _⟩
        · exact ⟨b₁, by rw [rational_cast_square_product, mul_comm]⟩
      obtain ⟨b', hb'⟩ := h2
      rw [hb', mul_right_comm, padicNorm.mul]
      calc _ ≤ (1 : ℚ) * 1 := mul_le_mul h1 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    choose z hz using h_loc_21562
    have hcz : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z = (N : ℚ) • p := funext fun k => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, ← hz k]
    refine ⟨z, ?_, fun x hx => ?_⟩
    · rw [hcz]; exact V.smul_mem _ hpV
    · rw [hcz, ← smul_sub, smul_dotProduct, hp x hx, smul_zero]

end

theorem theta_valuation_condition_8 (S : DerivationEmbeddingInvariance) : local_number_field_bounds S := by
  intro h_arg_9902 h_arg_445 h_arg_11563 D U₀ aeval_factorization
  obtain ⟨c0, hc0⟩ := h_arg_445 D
  obtain ⟨matrix_reduction_of_auxiliary_bounds, hct⟩ := h_arg_11563 D U₀ aeval_factorization
  have hdk := det_ne_zero_of_integral_system D.L D.y₀ D.mem
  refine ⟨2 * lie_bracket_bound D.L c0 + 4 * matrix_reduction_of_auxiliary_bounds, fun y hy k η combine_arithmetic_bounds h_loc_2362 => ?_⟩
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η combine_arithmetic_bounds h_loc_2362 1
  obtain ⟨p', b', s', hp', hpp', hb', h_loc_25035, -, hP'⟩ := hct y hy k η combine_arithmetic_bounds h_loc_2362 p
  have hV := (hc0 y combine_arithmetic_bounds.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ map_polynomial_family_comp, (map_polynomial_family_comp = b ∨ map_polynomial_family_comp = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → transform_compatible D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, complex_matrix_condition_9 O ((map_polynomial_family_comp : ℂ) • e χ)) ∧ ∀ s ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (h_arg_9902 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases mul_map_div_of_fixed : l = p
    · obtain ⟨e, ⟨he, h_mem_1483, 𝔱, -, -, commuting_matrix_polynomial_relation⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans mul_map_div_of_fixed))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_mem_1483, fun s hs => commuting_matrix_polynomial_relation s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_mem_1483, 𝔱, -, -, commuting_matrix_polynomial_relation⟩, -⟩ := hP l P mul_map_div_of_fixed
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_mem_1483, fun s hs => commuting_matrix_polynomial_relation s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, lie_103, h_le_6503, h_arg_7365⟩ := uniform_lie_bound_of_prime_bounds D.L hdk (adjoint_conjugate_bracket_coordinates y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨lie_103, h_arg_7365⟩, ?_⟩
  have hη : 0 ≤ η := h_loc_2362.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have h_le_7290 : ∀ (q map_polynomial_family_comp : ℕ), q.Prime → (q : ℝ) * map_polynomial_family_comp ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds →
      (map_polynomial_family_comp : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds := by
    intro q map_polynomial_family_comp hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) map_polynomial_family_comp]
  have hK : (lie_bracket_bound D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ lie_bracket_bound D.L c0 := by
    calc (lie_bracket_bound D.L c0 : ℝ) ≤ 2 ^ lie_bracket_bound D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (lie_bracket_bound D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_le_6503
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ lie_bracket_bound D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds) ^ 2 := by
        gcongr
        · exact h_le_7290 p b hp (by exact_mod_cast hpb)
        · exact h_le_7290 p' b' hp' (by exact_mod_cast h_loc_25035)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * lie_bracket_bound D.L c0 + 4 * matrix_reduction_of_auxiliary_bounds) := by ring

end finite_scale_index.BinaryPolynomial_1
