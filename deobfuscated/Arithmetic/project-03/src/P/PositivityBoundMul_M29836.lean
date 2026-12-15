module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

section
variable {K : Type} [Field K]

private theorem positivity_bound_mono {R S : ℝ} {x : K} (h : positivity_bound R x) (hRS : R ≤ S) :
    positivity_bound S x := ⟨h.1, fun σ => (h.2 σ).trans hRS⟩

private theorem positivity_bound_mul {R S : ℝ} {x y : K} (hR : 0 ≤ R) (h : positivity_bound R x)
    (h' : positivity_bound S y) : positivity_bound (R * S) (x * y) :=
  ⟨h.1.mul h'.1, fun σ => by
    rw [map_mul, norm_mul]; exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) hR⟩

private theorem positivity_bound_pow {R : ℝ} {x : K} (h : positivity_bound R x) (n : ℕ) :
    positivity_bound (R ^ n) (x ^ n) :=
  ⟨h.1.pow n, fun σ => by
    rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) n⟩

private theorem positivity_bound_nat_cast (n : ℕ) : positivity_bound (n : ℝ) (n : K) :=
  ⟨by exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))), fun σ => by simp⟩

end

private theorem positivity_bound_det {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {A : Matrix ι ι K}
    (h : ∀ i j, positivity_bound c (A i j)) :
    positivity_bound ((Fintype.card ι).factorial * c ^ Fintype.card ι) A.det := by
  refine ⟨IsIntegral.det fun i j => (h i j).1, fun σ => ?_⟩
  rw [RingHom.map_det]
  have := Matrix.det_le (A := σ.mapMatrix A) (abv := NormedField.toAbsoluteValue ℂ) (x := c)
    (fun i j => (h i j).2 σ)
  simpa [nsmul_eq_mul] using this

private theorem exp_poly_vanishing_of_initial_zeros (hV : skolem_zero_problem) {F : Type} [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F)
    (m : Fin n → ℕ) (P : Fin n → F[X]) (hinj : Function.Injective α) (eva_108 : ∀ i, α i ≠ 0)
    (hm : ∑ i, m i = N) (hP : ∀ i, (P i).degree < m i) (h0 : ∀ k < N, expPolySum_1 α P k = 0) :
    ∀ i, P i = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => P i ≠ 0
  let e := S.equivFin.symm
  have key := hV F N S.card (fun s => α (e s)) (fun s => P (e s))
    (hinj.comp (Subtype.val_injective.comp e.injective)) (fun s => eva_108 _) ?_ ?_
  · intro i
    by_contra hi
    have := key (e.symm ⟨i, by simp [S, hi]⟩)
    simp at this
    exact hi this
  · rw [Equiv.sum_comp e (fun b : S => (P b).natDegree + 1),
      Finset.sum_coe_sort S (fun b => (P b).natDegree + 1), ← hm]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
    exact (natDegree_lt_iff_degree_lt (Finset.mem_filter.1 hi).2).2 (hP i)
  · intro k hk
    rw [← h0 k hk]
    unfold expPolySum_1
    rw [Equiv.sum_comp e (fun b : S => (P b).eval (k : F) * α b ^ k),
      Finset.sum_coe_sort S (fun b => (P b).eval (k : F) * α b ^ k),
      Finset.sum_filter_of_ne (p := fun b => P b ≠ 0) (fun b _ h h0 => h (by rw [h0]; simp))]

theorem skolem_decidability_condition_holds : skolem_decidability_condition_1 := by
  classical
  intro hV K _ _ N M n α m b hinj eva_108 hα hm hb
  let ι := (i : Fin n) × Fin (m i)
  have hcard : Fintype.card ι = N := by simp [ι, hm]
  let e : ι ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let V : Matrix ι ι K := fun k p => ((e k : ℕ) : K) ^ (p.2 : ℕ) * α p.1 ^ (e k : ℕ)
  let poly : (ι → K) → Fin n → K[X] := fun v i => ∑ j : Fin (m i), C (v ⟨i, j⟩) * X ^ (j : ℕ)
  have exists_weighted_homogeneous_monic_relation : ∀ v i, (poly v i).degree < m i := fun v i => degree_sum_fin_lt _
  have exi_115 : ∀ v k, expPolySum_1 α (poly v) (e k) = V.mulVec v k := by
    intro v k
    simp only [expPolySum_1, poly, Matrix.mulVec, dotProduct, V, eval_finsetSum, Finset.sum_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ v i (j : Fin (m i)), (poly v i).coeff j = v ⟨i, j⟩ := by
    intro v i j
    simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun l _ hl => if_neg fun h => hl (Fin.ext h.symm)) (by simp)]
    simp
  have hD : V.det ≠ 0 := by
    intro h
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := exp_poly_vanishing_of_initial_zeros hV N n α m (poly v) hinj eva_108 hm (exists_weighted_homogeneous_monic_relation v) (fun k hk => by
      have := exi_115 v (e.symm ⟨k, hk⟩)
      rw [height_cons_one_le_sum] at this
      simpa using this)
    exact wed_100 (funext fun p => by rw [← co_mul_vec_eq_map_of_real_mul_vec v p.1 p.2, this]; simp)
  have hM : (1 : ℝ) ≤ M + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have h_le_2148 : ∀ k p, positivity_bound ((N : ℝ) ^ N * (M + 1) ^ N) (V k p) := by
    intro k p
    have hk := (e k).2
    have hj : (p.2 : ℕ) ≤ N := p.2.2.le.trans (hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    refine positivity_bound_mul (by positivity) (positivity_bound_mono (positivity_bound_pow (positivity_bound_nat_cast _) _) ?_)
      (positivity_bound_mono (positivity_bound_pow (hα _) _) (pow_le_pow_right₀ hM hk.le))
    exact_mod_cast (Nat.pow_le_pow_left hk.le _).trans (Nat.pow_le_pow_right (by omega) hj)
  have h_ne_zero_1195 : ∀ k, positivity_bound ((N : ℝ) ^ N * (M + 1) ^ N) ((b k : ℤ) : K) := by
    intro k
    have hk := k.2
    refine ⟨isIntegral_algebraMap (R := ℤ), fun σ => ?_⟩
    have h1 : ‖σ (b k : K)‖ ≤ M := by
      rw [map_intCast, Complex.norm_intCast]; exact_mod_cast hb k
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
    have h3 : (M + 1 : ℝ) ≤ (M + 1) ^ N := le_self_pow₀ hM (by omega)
    nlinarith
  have hcast : (recurrence_length_bound N M : ℝ) =
      (Fintype.card ι).factorial * ((N : ℝ) ^ N * (M + 1) ^ N) ^ Fintype.card ι := by
    rw [hcard]; unfold recurrence_length_bound; push_cast; ring
  refine ⟨V.det, poly (V.cramer fun k => (b (e k) : K)), hD, hcast ▸ positivity_bound_det h_le_2148, exists_weighted_homogeneous_monic_relation _, ?_, ?_⟩
  · intro i j
    by_cases hj : j < m i
    · rw [co_mul_vec_eq_map_of_real_mul_vec _ i ⟨j, hj⟩, Matrix.cramer_apply, hcast]
      refine positivity_bound_det fun k p => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [h_ne_zero_1195 _, h_le_2148 _ _]
    · rw [coeff_eq_zero_of_degree_lt ((exists_weighted_homogeneous_monic_relation _ i).trans_le (by exact_mod_cast not_lt.1 hj))]
      exact ⟨isIntegral_zero, fun σ => by simp⟩
  · intro k
    have := exi_115 (V.cramer fun k => (b (e k) : K)) (e.symm k)
    rw [Matrix.mulVec_cramer] at this
    simpa using this.symm

end w_arith.Roth_1.Subspace_1
