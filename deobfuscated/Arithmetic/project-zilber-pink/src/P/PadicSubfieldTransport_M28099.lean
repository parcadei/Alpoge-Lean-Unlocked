import P.NormSqMulPowLeSumOfSquares_M29378

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.SubobjectUltraproduct
open SiegelGeometry Matrix PolynomialMatrix_4.U.mv_polynomial_degree_bound_1 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

theorem up (exists_affine_fourth_power_repr : exponential_coordinate_list) (base_le_threshold : PadicLieComparison) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) : SubobjectUltraproduct := by
  intro g j 𝔩 τ₀ p hn hp
  have hs : ∀ i, p i ∈ exi_130 g := fun i => (hp i).1
  have n₁ : ∀ i, lie_subspace_compatible 𝔩 (p i) := fun i => ((polynomial_continuity_2 g 𝔩 τ₀ hn).2.1 _ (hp i)).1
  have ad : ∀ i, SmallRangeSequence (subobject_of_weighted_submodule (p i)) (p i) := fun i => ((exists_affine_fourth_power_repr g).2.2.2.2 _ (hs i)).1
  have nm : ∀ i, ∀ A ∈ subobject_of_weighted_submodule (p i), ∀ B ∈ 𝔩, A * B - B * A ∈ 𝔩 := fun i A hA => (𝔩.mem_normalizer_iff A).1
    (((exists_affine_fourth_power_repr g).2.2.2.2 _ (hs i)).2 _ (((exists_affine_fourth_power_repr g).2.2.1 𝔩 _).2 (n₁ i).2.2) hA)
  let 𝔥 : Lie (j * g) :=
    { carrier := φ ℚ '' {A | (∀ i, A i ∈ subobject_of_weighted_submodule (p i)) ∧ ∀ i k, A i - A k ∈ 𝔩}
      add_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        exact ⟨A + B, ⟨fun i => add_mem (a.1 i) (b.1 i), fun i k => by
          rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem (a.2 i k) (b.2 i k)⟩, map_add _ _ _⟩
      zero_mem' := ⟨0, ⟨fun _ => zero_mem _, fun _ _ => by simp⟩, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨A, a, rfl⟩
        exact ⟨c • A, ⟨fun i => (subobject_of_weighted_submodule (p i)).smul_mem c (a.1 i), fun i k => by
          rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact 𝔩.smul_mem c (a.2 i k)⟩, map_smul _ _ _⟩
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨A * B - B * A, ⟨fun i => (subobject_of_weighted_submodule (p i)).lie_mem (a.1 i) (b.1 i), fun i k => ?_⟩, by
          rw [map_sub, map_mul, map_mul]; rfl⟩
        convert sub_mem (nm k _ (a.1 k) _ (b.2 i k)) (nm i _ (b.1 i) _ (a.2 i k)) using 1
        simp only [Pi.sub_apply, Pi.mul_apply]
        noncomm_ring }
  have key : ∀ Y : Fin j → upper_half_plane_relation g ℝ, φ ℝ Y ∈ derivation_residue_set 𝔥 ↔ (∀ i, Y i ∈ derivation_residue_set (subobject_of_weighted_submodule (p i))) ∧ ∀ i k, Y i - Y k ∈ derivation_residue_set 𝔩 := fun Y => by
    have : ∀ l : ℝ →ₗ[ℚ] ℚ, (φ ℝ Y).map l ∈ 𝔥 ↔ (∀ i, (Y i).map l ∈ subobject_of_weighted_submodule (p i)) ∧ ∀ i k, (Y i - Y k).map l ∈ 𝔩 := fun l => by
      rw [normalized_inverse_map _ _ (map_zero l)]
      simp only [Matrix.map_sub _ (map_sub l)]
      exact (extension_map_injective _).mem_set_image
    simp only [mem_real_span_of_rational_duals, this]
    exact ⟨fun h => ⟨fun i l => (h l).1 i, fun i k l => (h l).2 i k⟩, fun h l => ⟨fun i => h.1 i l, fun i k => h.2 i k l⟩⟩
  have le : subobject_of_weighted_submodule (block_diagonal_adjoint p) ≤ 𝔥 := sInf_le (show complex_of_rooted_direction_system (block_diagonal_adjoint p) ∈ derivation_residue_set 𝔥 by
    rw [local_components_realize_algebra hs, key]
    exact ⟨fun i => (ad i).2.2, fun i k => by simpa using sub_mem (hp i).2 (hp k).2⟩)
  let T := (derivation_residue_set 𝔥 ⊓ dist_le_of_approximates_linear (block_diagonal_adjoint p)).comap (φ ℝ).toLinearMap
  have h₁ : finrank ℝ ↥(derivation_residue_set (subobject_of_weighted_submodule (block_diagonal_adjoint p)) ⊓ dist_le_of_approximates_linear (block_diagonal_adjoint p)) ≤ finrank ℝ T := by
    refine (Submodule.finrank_mono fun X hX => ?_).trans (T.finrank_map_le (φ ℝ).toLinearMap)
    obtain ⟨Y, rfl⟩ : X ∈ LinearMap.range (φ ℝ).toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨A, -, rfl⟩, rfl⟩; exact ⟨_, (realify_matrix_family A).symm⟩) (derivation_residue_set_mono_1 le hX.1)
    exact ⟨Y, ⟨derivation_residue_set_mono_1 le hX.1, hX.2⟩, rfl⟩
  have inf : ∀ i Y, Y ∈ derivation_residue_set 𝔩 → Y ∈ derivation_residue_set (subobject_of_weighted_submodule (p i)) → Y ∈ derivation_residue_set (𝔩 ⊓ subobject_of_weighted_submodule (p i)) := fun i Y a b =>
    (mem_real_span_of_rational_duals _ _).2 fun l => ⟨(mem_real_span_of_rational_duals _ _).1 a l, (mem_real_span_of_rational_duals _ _).1 b l⟩
  have h₂ : ∀ i, finrank ℝ ↥(derivation_residue_set (𝔩 ⊓ subobject_of_weighted_submodule (p i)) ⊓ dist_le_of_approximates_linear (p i)) ≤
      2 * finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (subobject_of_weighted_submodule (p i)) (p i)) := fun i => by
    obtain ⟨-, -, a, b⟩ := (base_le_threshold g _ (hs i)).2.2.2 (𝔩 ⊓ subobject_of_weighted_submodule (p i)) ⟨hs i, fun A hA => hn.2.1 A hA.1, fun A hA =>
      inf i _ ((n₁ i).2.2 A hA.1) (((polynomial_matrix_data_5 g _).2.1 _ (ad i)).1.2.2 A hA.2)⟩
    have m : ∀ 𝔪, 𝔩 ⊓ subobject_of_weighted_submodule (p i) ≤ 𝔪 → slice (𝔩 ⊓ subobject_of_weighted_submodule (p i)) (p i) ≤ slice 𝔪 (p i) := fun 𝔪 h =>
      Submodule.span_mono fun s hs => ⟨hs.1, Submodule.span_mono (Set.image_mono h) hs.2⟩
    rw [b, ← a]
    exact Nat.mul_le_mul_left 2 (Submodule.finrank_mono (le_inf (m _ inf_le_left) (m _ inf_le_right)))
  have h₃ : finrank ℝ T ≤ 4 * g ^ 2 + ∑ i, finrank ℝ ↥(derivation_residue_set (𝔩 ⊓ subobject_of_weighted_submodule (p i)) ⊓ dist_le_of_approximates_linear (p i)) := by
    rcases j with _ | j
    · exact finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
    let π : T →ₗ[ℝ] upper_half_plane_relation g ℝ := (LinearMap.proj 0).comp T.subtype
    rw [← π.finrank_range_add_finrank_ker, ← finrank_pi_fintype]
    refine Nat.add_le_add ((Submodule.finrank_le _).trans_eq (by simp [finrank_matrix]; ring))
      (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => LinearMap.codRestrict _
        ((LinearMap.proj i).comp (T.subtype.comp (LinearMap.ker π).subtype)) fun Y => ?_) fun Y Z h =>
          Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))))
    obtain ⟨a, b⟩ := (key _).1 Y.1.2.1
    have := b i 0
    rw [show Y.1.1 0 = 0 from Y.2, sub_zero] at this
    exact ⟨inf i _ this (a i), (mem_block_diagonal_iff hs _).1 Y.1.2.2 i⟩
  have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₂ i
  rw [← Finset.mul_sum] at h₄
  unfold sd dyadic_quadratic_valuation_bound
  omega
theorem padic_subfield_transport (exists_affine_fourth_power_repr : exponential_coordinate_list) (base_le_threshold : PadicLieComparison) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) : subobject_ultraproduct_of_degree_bound := fun _ => up exists_affine_fourth_power_repr base_le_threshold polynomial_continuity_2 polynomial_matrix_data_5

end PolynomialMatrix_4.U.SubobjectUltraproduct
