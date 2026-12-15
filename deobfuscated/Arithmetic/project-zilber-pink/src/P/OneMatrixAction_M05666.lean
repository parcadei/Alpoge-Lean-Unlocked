module
public import P.Count_M56815

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ShrinkingBallSystem
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section AdmissibleSubobjectAction
variable {R : Type} [CommRing R]

theorem binary_map_apply_eq_sum {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    arithmeticAction_1 W t x k = ∑ i, t k i • x i := rfl

theorem matrix_mul_action_eq_comp_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) := Ari_102.matrix_mul_action_eq_comp_apply s t x

theorem one_matrix_action {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    arithmeticAction_1 W (1 : Matrix ι ι R) x = x := Ari_102.one_matrix_action x

variable {M : int_102.{u} R}

theorem variable_pow_eq_sum_iff_map {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction_1 M.W t x = y := Iff.rfl

theorem mem_matrix_preimage_iff {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.exi_108 t).1 ↔ arithmeticAction_1 M.W t x ∈ S.1 := Iff.rfl

theorem mem_inf_iff_1 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem mem_bot_of_empty_variables {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_sum_index_submodule_iff {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.sum_index_submodule S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem subobject_ext {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := int_102.Sub.ext h

theorem ring_map_comp_compatible (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := int_102.Sub.ring_map_comp_compatible s t S

theorem map_one_1 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := int_102.Sub.map_one_1 S

theorem matrix_map_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ int_102.Sub.exi_108 t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : arithmeticAction_1 M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = arithmeticAction_1 M.W (s * t) x := by rw [h, Ari_102.one_matrix_action]
    _ = 0 := by rw [Ari_102.matrix_mul_action_eq_comp_apply, h0, map_zero]

theorem sub_eq_bot_of_is_empty [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  int_102.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem rel_le_map_of_left_inverse (N : RelativeSubmoduleMeasure.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toint_102.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.toint_102.Sub κ).exi_108 t = ⊥ := by
    simpa using matrix_map_bot (M := N.toint_102) h (⊤ : N.toint_102.Sub ι)
  have hY : (Y.map t).exi_108 t = Y := by rw [int_102.Sub.inf_comap_map_eq_sup, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] at h2
  rw [← h2, h1, hY]

theorem subspace_measure_nonneg_1 {N : Fin_101.{u} R} (S : N.Sub ι) : 0 ≤ Fin_101.eta_100 S := ENNReal.toReal_nonneg

theorem map_size_le {N : Fin_101.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : Fin_101.eta_100 (M := N) (S.map t) ≤ Fin_101.eta_100 S := Fin_101.map_size_le t S

theorem bounded_ratio_of_right_inverse {N : Fin_101.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : Fin_101.eta_100 (M := N) (S.map t) = Fin_101.eta_100 S := by
  have e := Fin_101.weight_eq_map_add_inf_ker t S
  rw [matrix_map_bot (M := N.toint_102) h S, Fin_101.bottom_weight_eq_zero, add_zero] at e
  exact e.symm

end AdmissibleSubobjectAction

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem transcendence_basis_comparison [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * cast_int_matrix ℚ g = 1 := by
  classical
  have int_109 : LinearIndependent ℤ (cast_int_matrix ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, cast_int_matrix, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (cast_int_matrix ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 int_109)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (cast_int_matrix ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (cast_int_matrix ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : DenseRationalPlaceSystem}
open DenseRationalPlaceSystem

theorem auxiliary_space_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) = prime_degree_bounds_map_cast_int_matrix (s * t) S := by
  simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, int_102.Sub.ring_map_comp_compatible, cast_int_matrix_mul]

theorem rank_image_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix g S) = Fin_101.eta_100 S := by
  classical exact (transcendence_basis_comparison hg).elim fun _ hs => bounded_ratio_of_right_inverse hs S

theorem matrix_subspace_measure_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.matrix_subspace_measure t S = 0 := by simp [DenseRationalPlaceSystem.matrix_subspace_measure, DenseRationalPlaceSystem.matrix_defect_eq_zero_of_left_inverse _ h S]

theorem prime_log_tsum_le {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem matrix_subspace_measure_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure (s * t) S ≤ A.matrix_subspace_measure s (prime_degree_bounds_map_cast_int_matrix t S) + A.matrix_subspace_measure t S := by
  unfold DenseRationalPlaceSystem.matrix_subspace_measure
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (DenseRationalPlaceSystem.local_matrix_error_mul_le ℓ s t S) zero_le

private theorem equiv_matrix_mul_symm (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    reindexing_matrix R e * reindexing_matrix R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [reindexing_matrix, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [reindexing_matrix, Ne.symm hk]
  · simp

theorem log_bound_induction_reindex (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexing_matrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.LogBoundInduction κ (prime_degree_bounds_map_cast_int_matrix t S) a c X y) :
    A.matrix_subspace_measure t S = 0 ∧ A.LogBoundInduction ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨matrix_subspace_measure_of_left_inverse (equiv_matrix_mul_symm ℤ e) S, ?_⟩
  have hc : cast_int_matrix ℚ (reindexing_matrix ℤ e.symm) = reindexing_matrix ℚ e.symm := by
    ext k i; simp only [cast_int_matrix, reindexing_matrix, Matrix.map_apply]; split_ifs <;> simp
  have hS : DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes e (prime_degree_bounds_map_cast_int_matrix (reindexing_matrix ℤ e.symm) S) = S := by
    show int_102.Sub.map (reindexing_matrix ℚ e) (int_102.Sub.map (cast_int_matrix ℚ (reindexing_matrix ℤ e.symm)) S) = S
    rw [int_102.Sub.ring_map_comp_compatible, hc, equiv_matrix_mul_symm, int_102.Sub.map_one_1]
  exact hS ▸ h.exists_perm_iff_constant_on_classes e

end ShrinkingBallSystem
end Ari_102
