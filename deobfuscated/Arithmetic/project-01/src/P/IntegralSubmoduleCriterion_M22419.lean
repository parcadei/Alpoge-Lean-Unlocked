module

public import P.IntegralSubmoduleConditionOfPair_M83615

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open DirectSum Polynomial

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
  [GradedAlgebra 𝒜]

private noncomputable def scale_algebra_end {c : k} (hc : c ≠ 0) : A →ₐ[k] A :=
  (toAlgebra k (fun i ↦ 𝒜 i) (fun i ↦ c ^ i • (𝒜 i).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, zpow_add₀ hc]
      rw [smul_mul_smul_comm])).comp (decomposeAlgEquiv 𝒜).toAlgHom

private lemma graded_scaling_apply {c : k} (hc : c ≠ 0) {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) :
    scale_algebra_end 𝒜 hc a = c ^ i • a := by
  simp only [scale_algebra_end, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha, toAlgebra_apply]
  exact toSemiring_of (fun i ↦ (c ^ i • (𝒜 i).subtype).toAddMonoidHom) _ _ i _

private lemma graded_scale_eq_sum_decomposition [∀ i (x : 𝒜 i), Decidable (x ≠ 0)] {c : k} (hc : c ≠ 0)
    (x : A) :
    scale_algebra_end 𝒜 hc x = ∑ i ∈ (decompose 𝒜 x).support, c ^ i • (decompose 𝒜 x i : A) := by
  conv_lhs => rw [← sum_support_decompose 𝒜 x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ graded_scaling_apply 𝒜 hc (decompose 𝒜 x i).2

private lemma graded_scaling_preserves_integrality (S : Subalgebra k A)
    (hS : ∀ x ∈ S, ∀ i, (decompose 𝒜 x i : A) ∈ S) {c : k} (hc : c ≠ 0) {x : A}
    (hx : IsIntegral S x) : IsIntegral S (scale_algebra_end 𝒜 hc x) := by
  classical
  have is_unit_of_matrix_base_change : ∀ s : S, scale_algebra_end 𝒜 hc s ∈ S := fun s ↦ by
    rw [graded_scale_eq_sum_decomposition]
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (hS _ s.2 i) _
  exact hx.map_of_comp_eq (((scale_algebra_end 𝒜 hc).comp S.val).codRestrict S is_unit_of_matrix_base_change : S →+* S)
    (scale_algebra_end 𝒜 hc : A →+* A) (RingHom.ext fun _ ↦ rfl)

theorem integral_submodule_criterion_1 : integral_submodule_condition_4 := by
  classical
  intro k A _ _ _ _ 𝒜 _ S hS x hx i₀
  set T := (decompose 𝒜 x).support
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (insert 0 ((T ×ˢ T).biUnion fun p ↦ (nthRoots (p.1 - p.2).natAbs (1 : k)).toFinset))
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (fun i : ℤ ↦ c ^ i) T := by
    intro i hi j hj hij
    by_contra eva_108
    refine hc (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨(i, j), Finset.mk_mem_product hi hj, ?_⟩))
    have h1 : c ^ (i - j) = 1 := by
      rw [zpow_sub₀ hc0]
      exact (div_eq_one_iff_eq (zpow_ne_zero _ hc0)).2 hij
    rw [Multiset.mem_toFinset, mem_nthRoots (Int.natAbs_pos.2 (sub_ne_zero.2 eva_108))]
    generalize i - j = m at h1 ⊢
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m <;> simpa using h1
  by_cases hi₀ : i₀ ∈ T
  swap
  · rw [DFinsupp.notMem_support_iff.1 hi₀]
    exact isIntegral_zero
  have ten_101 (n : ℕ) : IsIntegral S (∑ i ∈ T, (c ^ i) ^ n • (decompose 𝒜 x i : A)) := by
    have := graded_scaling_preserves_integrality 𝒜 S hS (pow_ne_zero n hc0) hx
    rw [graded_scale_eq_sum_decomposition] at this
    convert this using 3 with i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  set p := Lagrange.basis T (fun i : ℤ ↦ c ^ i) i₀
  have h_loc_22623 : ∑ n ∈ Finset.range (p.natDegree + 1),
      p.coeff n • ∑ i ∈ T, (c ^ i) ^ n • (decompose 𝒜 x i : A) = decompose 𝒜 x i₀ := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_eq_single i₀]
    · rw [← Finset.sum_smul, ← eval_eq_sum_range, Lagrange.eval_basis_self hinj hi₀, one_smul]
    · intro i hi eva_108
      rw [← Finset.sum_smul, ← eval_eq_sum_range, Lagrange.eval_basis_of_ne eva_108.symm hi, zero_smul]
    · exact fun h ↦ absurd hi₀ h
  rw [← h_loc_22623]
  exact Finset.sum_induction _ (IsIntegral S) (fun _ _ ↦ IsIntegral.add) isIntegral_zero
    fun n _ ↦ (ten_101 n).smul _

end w_arith.AbelianHeights_1.dedekind_fiber
