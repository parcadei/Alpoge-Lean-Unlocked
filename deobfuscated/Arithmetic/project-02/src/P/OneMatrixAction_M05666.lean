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
    (x : ι → W) : arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) := by
  funext m
  simp only [binary_map_apply_eq_sum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem one_matrix_action {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    arithmeticAction_1 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [binary_map_apply_eq_sum, Matrix.one_apply]

variable {M : int_102.{u} R}

theorem variable_pow_eq_sum_iff_map {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction_1 M.W t x = y := Submodule.mem_map

theorem mem_matrix_preimage_iff {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.exi_108 t).1 ↔ arithmeticAction_1 M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_inf_iff_1 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem mem_bot_of_empty_variables {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_sum_index_submodule_iff {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.sum_index_submodule S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem subobject_ext {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem ring_map_comp_compatible (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine subobject_ext fun z => ?_
  simp only [variable_pow_eq_sum_iff_map, matrix_mul_action_eq_comp_apply]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem map_one_1 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine subobject_ext fun z => ?_
  simp only [variable_pow_eq_sum_iff_map, one_matrix_action]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem matrix_map_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ int_102.Sub.exi_108 t ⊥ = ⊥ := by
  refine subobject_ext fun x => ?_
  rw [mem_inf_iff_1, mem_matrix_preimage_iff, mem_bot_of_empty_variables, mem_bot_of_empty_variables]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← one_matrix_action (R := R) x, ← h, matrix_mul_action_eq_comp_apply, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem sub_eq_bot_of_is_empty [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  subobject_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => mem_bot_of_empty_variables.2 rfl, fun _ => S.1.zero_mem⟩

theorem rel_le_map_of_left_inverse (N : RelativeSubmoduleMeasure.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toint_102.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.rel_map_le s (X.map t) (Y.map t)
  rwa [ring_map_comp_compatible, ring_map_comp_compatible, h, map_one_1, map_one_1] at this

theorem subspace_measure_nonneg_1 {N : Fin_101.{u} R} (S : N.Sub ι) : 0 ≤ Fin_101.eta_100 S := ENNReal.toReal_nonneg

theorem map_size_le {N : Fin_101.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : Fin_101.eta_100 (M := N) (S.map t) ≤ Fin_101.eta_100 S := by
  rw [Fin_101.weight_eq_map_add_inf_ker t S]
  exact le_add_of_nonneg_right (subspace_measure_nonneg_1 _)

theorem bounded_ratio_of_right_inverse {N : Fin_101.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : Fin_101.eta_100 (M := N) (S.map t) = Fin_101.eta_100 S := by
  rw [Fin_101.weight_eq_map_add_inf_ker t S, matrix_map_bot h, Fin_101.bottom_weight_eq_zero, add_zero]

end AdmissibleSubobjectAction

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem transcendence_basis_comparison [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * cast_int_matrix ℚ g = 1 := by
  have dif_105 : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, wed_100, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact wed_100 (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (cast_int_matrix ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast dif_105
  refine ⟨(cast_int_matrix ℚ (g.transpose * g))⁻¹ * cast_int_matrix ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← cast_int_matrix_mul, Matrix.nonsing_inv_mul _ hunit]

variable {A : DenseRationalPlaceSystem}
open DenseRationalPlaceSystem

theorem auxiliary_space_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) = prime_degree_bounds_map_cast_int_matrix (s * t) S := by
  rw [prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, ring_map_comp_compatible, cast_int_matrix_mul]

theorem rank_image_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix g S) = Fin_101.eta_100 S := by
  classical
  obtain ⟨s, hs⟩ := transcendence_basis_comparison hg
  exact bounded_ratio_of_right_inverse hs S

theorem matrix_subspace_measure_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.matrix_subspace_measure t S = 0 := by
  simp [matrix_subspace_measure, matrix_defect_eq_zero_of_left_inverse _ h]

theorem prime_log_tsum_le {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem matrix_subspace_measure_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure (s * t) S ≤ A.matrix_subspace_measure s (prime_degree_bounds_map_cast_int_matrix t S) + A.matrix_subspace_measure t S := by
  rw [matrix_subspace_measure, matrix_subspace_measure, matrix_subspace_measure, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (local_matrix_error_mul_le ℓ s t S) _

theorem log_bound_induction_reindex (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexing_matrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.LogBoundInduction κ (prime_degree_bounds_map_cast_int_matrix t S) a c X y) :
    A.matrix_subspace_measure t S = 0 ∧ A.LogBoundInduction ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : reindexing_matrix ℤ e * t = 1 := by
    ext i j
    simp [ht, reindexing_matrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : reindexing_matrix ℚ e = cast_int_matrix ℚ (reindexing_matrix ℤ e) := by
    ext i j
    simp [reindexing_matrix]
  have hS : exists_perm_iff_constant_on_classes e (prime_degree_bounds_map_cast_int_matrix t S) = S := by
    rw [exists_perm_iff_constant_on_classes, hcast, ← prime_degree_bounds_map_cast_int_matrix, auxiliary_space_mul, hinv, prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_one_1, map_one_1]
  refine ⟨matrix_subspace_measure_of_left_inverse hinv S, ?_⟩
  have := h.exists_perm_iff_constant_on_classes e
  rwa [hS] at this

end ShrinkingBallSystem
end Ari_102
