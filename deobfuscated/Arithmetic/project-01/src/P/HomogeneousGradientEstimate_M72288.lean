import P.AlgebraicIndependentOfAdjoinEqTop_M06556
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.transform_compatible_at
open Matrix DualLieFrames.T ComplexArithmetic.K
open scoped ComplexOrder
variable {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ}

theorem gram_form_eq_quadratic_of_sum (h : H.PosDef) : ∃ B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ, (∀ z y, (weighted_product_bound H z y).im = B z y) ∧ (∀ z y, B z y = -B y z) ∧ ∀ z, B z = 0 → z = 0 := by
  refine ⟨LinearMap.mk₂ ℝ (fun z y => (weighted_product_bound H z y).im) (fun a b c => by simp [weighted_product_bound, mulVec_add]) (fun r a b => by simp [weighted_product_bound, mulVec_smul])
    (fun a b c => by simp [weighted_product_bound]) fun r a b => by simp [weighted_product_bound], fun _ _ => rfl, fun z y => ?_, fun z o => by_contra fun n => (h.re_dotProduct_pos n).ne' ?_⟩
  · show (weighted_product_bound H z y).im = -(weighted_product_bound H y z).im
    rw [weighted_product_bound, weighted_product_bound, star_dotProduct, star_mulVec, h.1.eq, ← dotProduct_mulVec]
    rfl
  · simpa [weighted_product_bound] using LinearMap.congr_fun o (Complex.I • z)
theorem exists_integer_basis_of_coeff_bound (k : PeriodPairCorrespondence Λ) {B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} (alt : ∀ z y, B z y = -B y z) (nd : ∀ z, B z = 0 → z = 0) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, B l l' = n) :
    ∃ (e f : Fin g → Fin g → ℂ) (d : Fin g → ℕ), (∀ i, e i ∈ Λ ∧ f i ∈ Λ ∧ d i ≠ 0) ∧ (∀ i j, B (e i) (e j) = 0 ∧ B (f i) (f j) = 0 ∧ B (e i) (f j) = if i = j then (d i : ℝ) else 0) ∧
      ∀ w ∈ Λ, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  have := ZLattice.module_finite ℝ Λ.toIntSubmodule
  have := ZLattice.module_free ℝ Λ.toIntSubmodule
  choose n hn using fun l l' : Λ.toIntSubmodule => int l l.2 l' l'.2
  have j := Int.cast_injective (α := ℝ)
  obtain ⟨β, hβ⟩ : ∃ β : Λ.toIntSubmodule →ₗ[ℤ] Λ.toIntSubmodule →ₗ[ℤ] ℤ, ∀ u v, B u.1 v.1 = β u v :=
    ⟨LinearMap.mk₂ ℤ n (fun a b c => j (by simp [← hn])) (fun r a b => j (by rw [← hn, Submodule.coe_smul, map_zsmul, LinearMap.smul_apply, hn, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]))
      (fun a b c => j (by simp [← hn])) fun r a b => j (by rw [← hn, Submodule.coe_smul, map_zsmul, hn, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]), hn⟩
  obtain ⟨e, f, d, d0, eval_product_coeff_relation, admissible_weight_valuation_bound_1, lie_generators_eq_smul, sp⟩ := PlaneCurveParametrizationData.J.exists_symplectic_elementary_divisor_basis (β := β) (g := g) (fun u v => j (by rw [Int.cast_neg, ← hβ, ← hβ, alt]))
    (fun u o => Subtype.ext (nd _ (LinearMap.ext_on k.2 fun v m => (hβ u ⟨v, m⟩).trans (by simp [o]))))
    (by rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fin_fun])
  refine ⟨fun i => e i, fun i => f i, d, fun i => ⟨(e i).2, (f i).2, d0 i⟩, fun i j => ⟨by simp [hβ, eval_product_coeff_relation], by simp [hβ, admissible_weight_valuation_bound_1], by simp [hβ, lie_generators_eq_smul]⟩, fun w m => ?_⟩
  obtain ⟨a, b, p⟩ := sp ⟨w, m⟩
  exact ⟨a, b, (congrArg Subtype.val p).trans (by rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]; rfl)⟩
theorem exists_uniform_residue_bound (a c : Fin g → Fin g → ℂ) (i j : Fin g) : (((of a)ᵀ)ᴴ * H * (of c)ᵀ) i j = weighted_product_bound H (c j) (a i) := by rw [Matrix.mul_assoc]; rfl
theorem homogeneous_gradient_estimate (a : Fin g → Fin g → ℂ) (x : Fin g → ℝ) : (of a)ᵀ *ᵥ complex_of_rooted_direction_system x = ∑ i, x i • a i := funext fun k => by simp [mulVec, dotProduct, complex_of_rooted_direction_system, mul_comm]
theorem prime_specialization_of_uniformizer (k : PeriodPairCorrespondence Λ) (h : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (weighted_product_bound H l l').im = n) : ∃ (e f : Fin g → Fin g → ℂ) (n : ℕ) (T : V (Fin g) → Fin g → ℂ),
    (of f)ᵀ.det ≠ 0 ∧ Adj_101 ((of f)ᵀ⁻¹ * (of e)ᵀ) ∧ n ≠ 0 ∧ (∀ a, (of f)ᵀ *ᵥ eve_101 ((of f)ᵀ⁻¹ * (of e)ᵀ) a = T a) ∧ (∀ a, T a ∈ Λ → a ∈ BranchedFiberData g) ∧ (∀ a ∈ BranchedFiberData g, T (n • a) ∈ Λ) ∧
      ∀ a b, sym a b = (weighted_product_bound H (T a) (T b)).im := by
  obtain ⟨B, hB, alt, nd⟩ := gram_form_eq_quadratic_of_sum h
  obtain ⟨e, f, d, m, p, sp⟩ := exists_integer_basis_of_coeff_bound k alt nd fun l a l' b => hB l l' ▸ int l a l' b
  have d0 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (m i).2.2
  obtain ⟨f', hf'⟩ : ∃ f' : Fin g → Fin g → ℂ, ∀ i, f' i = (d i : ℝ)⁻¹ • f i := ⟨_, fun _ => rfl⟩
  have admissible_weight_valuation_bound_1 : ∀ i j, B (f' i) (f' j) = 0 := fun i j => by simp only [hf', map_smul, LinearMap.smul_apply, (p i j).2.1, smul_zero]
  have lie_generators_eq_smul : ∀ i j, B (e i) (f' j) = if i = j then 1 else 0 := fun i j => by
    rw [hf', map_smul, (p i j).2.2]
    split_ifs with q
    exacts [q ▸ inv_mul_cancel₀ (d0 i), smul_zero _]
  obtain ⟨dt, sg⟩ := period_matrix_of_imaginary_pairings (N := (of f')ᵀ) (E := (of e)ᵀ) h one_pos (fun i j => by rw [exists_uniform_residue_bound, hB, admissible_weight_valuation_bound_1]) (fun i j => by rw [exists_uniform_residue_bound, hB, (p j i).1]) fun i j => by
    rw [exists_uniform_residue_bound, hB, lie_generators_eq_smul]
    exact if_congr eq_comm rfl rfl
  obtain ⟨T, hT⟩ : ∃ T : V (Fin g) →ₗ[ℝ] Fin g → ℂ, ∀ a, T a = ∑ i, a.1 i • e i + ∑ i, a.2 i • f' i :=
    ⟨(Fintype.linearCombination ℝ e).coprod (Fintype.linearCombination ℝ f'), fun _ => rfl⟩
  have t : ∀ a, (of f')ᵀ *ᵥ eve_101 ((of f')ᵀ⁻¹ * (of e)ᵀ) a = T a := fun a => by
    rw [eve_101, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ dt.isUnit, homogeneous_gradient_estimate, homogeneous_gradient_estimate, hT]
  refine ⟨e, f', ∏ i, d i, T, dt, sg, Finset.prod_ne_zero_iff.2 fun i _ => (m i).2.2, t, fun a o => ?_, fun a o => ?_, fun a b => ?_⟩
  · obtain ⟨u, v, q⟩ := sp _ o
    refine AddSubgroup.subset_closure ⟨(u, fun i => v i * d i), eq_of_scale_estimate_eq sg (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 dt.isUnit) ?_)⟩
    rw [t, t, q, hT]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ _ _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hf', smul_smul, ← Int.cast_smul_eq_zsmul ℝ]
    exact congrArg (· • f i) (by simp [exists_kernel_vector_or_bounded_multiplier, d0])
  · rw [map_nsmul]
    refine (AddSubgroup.closure_le (Λ.comap ((∏ i, d i) • T).toAddMonoidHom)).2 ?_ o
    rintro _ ⟨l, rfl⟩
    show (∏ i, d i) • T (exists_kernel_vector_or_bounded_multiplier l) ∈ Λ
    rw [hT, smul_add, Finset.smul_sum (f := fun i => (exists_kernel_vector_or_bounded_multiplier l).2 i • f' i)]
    refine add_mem (nsmul_mem (sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℝ (l.1 i) (e i)).symm ▸ zsmul_mem (m i).1 _) _) (sum_mem fun i _ => ?_)
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [hc, smul_comm, mul_comm, mul_smul, hf', ← Nat.cast_smul_eq_nsmul ℝ (d i), smul_inv_smul₀ (d0 i)]
    exact (Int.cast_smul_eq_zsmul ℝ (l.2 i) (c • f i)).symm ▸ zsmul_mem (nsmul_mem (m i).2.1 c) _
  · have gradient_eq_fderiv_sum : ∀ i j, B (f' i) (e j) = -if j = i then 1 else 0 := fun i j => by rw [alt, lie_generators_eq_smul]
    have eval_product_coeff_relation := fun i j => (p i j).1
    rw [hB, hT, hT, sym, dotProduct_comm a.1, dotProduct_comm a.2]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, eval_product_coeff_relation, admissible_weight_valuation_bound_1, lie_generators_eq_smul, gradient_eq_fderiv_sum]
    simp [dotProduct, sub_eq_neg_add]

end CanonicalHeights_1.P.transform_compatible_at
