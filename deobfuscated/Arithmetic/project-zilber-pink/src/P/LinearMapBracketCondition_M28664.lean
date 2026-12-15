import P.TangentMinorCrossIdentity_M02029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticAlgebra.MatrixSubspaceNorms
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.Lie finite_scale_index.LT finite_scale_index.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : IsHypersurfacePresentation} {L' : IntegralLieBracket m} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} {J' : complex_coordinate_condition m ℝ}

theorem adjoint_intertwining_submodules {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (exists_uniform_power_eq : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ homogeneous_system_of_integral_extension L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' prime_quotient_substitution_relations L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ homogeneous_system_of_integral_extension D.L → u ∈ homogeneous_system_of_integral_extension L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [ad_add_3, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have residue_coordinate_1 : D.X = normalized_coordinate_ratio D.L y '' block_diagonal_adjoint D.L y := (connectedComponentIn_eq h).trans (map_mem_valuation_subring_iff h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (map_mem_valuation_subring_iff h').1.le a
    obtain ⟨Y, -, d, -⟩ := exists_normalized_orbit_representative h' c
    refine ⟨?_, l ((exists_uniform_power_eq _).2 ⟨normalized_coordinate_ratio L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := exp_mul_vec_of_eigenvector (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← intertwine_exp (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_ad_mem (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ block_diagonal_adjoint D.L y ∩ V, Φ *ᵥ (ψ (normalized_coordinate_ratio D.L y c - y) + J') + (y - Φ *ᵥ J') = normalized_coordinate_ratio D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (exists_uniform_power_eq _).1 ((normalized_sub_mem_iff h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := residue_coordinate_1.le a
  have i := b y m _ (l (b y m _ ((normalized_sub_mem_iff h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : affine_map_intertwines D.L y *ᵥ c' = -c' := d.1
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((convex_adjoint_domain.inter V.convex).isPreconnected.image (fun c => ψ (normalized_coordinate_ratio D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((continuous_at_coordinate_ratio i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(block_diagonal_adjoint_zero h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (residue_coordinate_1.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (block_diagonal_adjoint_zero h₀).2]
theorem ad_mem_derived_subspace : ∀ x ∈ derivation_residue_set U, ∀ x' ∈ derivation_residue_set U, ad D.L ℝ x *ᵥ x' ∈ derivation_residue_set (D.aev_100 U) :=
  ad_mem_of_rational_generators fun x a x' b => rational_cast_mem_real_span (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem lie_subspace_of_subspace (h : D.Sub U) : Lie.Sub D.L (exists_uniform_bound_of_small_sq_integral U) := fun x a w b => (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral U).comap (B D.L (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field u)) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)) ∈ exists_uniform_bound_of_small_sq_integral U by rw [← coordinates_ad_mul_vec, real_ad_rat]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.SmallRangeSequence U y)
include h
theorem linear_map_bracket_condition : D.aev_100 U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem derivative_lie_compatible : D.lie_subspace_compatible (D.aev_100 U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, linear_map_bracket_condition h a, x', linear_map_bracket_condition h b, rfl⟩,
  fun _ a => ad_mem_derived_subspace y h.2.2 _ (rational_cast_mem_real_span (linear_map_bracket_condition h a))⟩
theorem exists_residue_representative_mod_inf {u} (m : u ∈ derivation_residue_set U) : ∃ b ∈ derivation_residue_set (D.aev_100 U), u - b ∈ derivation_residue_set (U ⊓ D.exists_common_valuation_denominator U) := by
  obtain ⟨b, i, j⟩ := exists_orthogonal_projection_1 _ (pairing_radical_eq_zero (derivative_lie_compatible h)) u
  have k := sub_mem m (derivation_residue_set_le_iff.2 (linear_map_bracket_condition h) i)
  exact ⟨b, i, derivation_residue_inf.ge ⟨k, mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun x a => pairing_radical_eq_zero (lie_compatible_of_small_range h) _ (lie_sub_of_sub h.2.1 x a _ k) fun x' a' => by
    rw [ad_skew_adjoint, j _ (ad_mem_derived_subspace x a x' a'), neg_zero]⟩⟩
theorem central_residue_eq_zero {w} (m : w ∈ derivation_residue_set (D.aev_100 U)) (c : ∀ x ∈ derivation_residue_set (D.aev_100 U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ derivation_residue_set U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := exists_residue_representative_mod_inf h a
    rw [ad_mul_vec_eq_neg_swap, ← sub_add_cancel u b, mulVec_add, c b i, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (derivation_residue_inf.le j).2 w (derivation_residue_set_le_iff.2 (linear_map_bracket_condition h) m), add_zero, neg_zero]
  refine pairing_radical_eq_zero (derivative_lie_compatible h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((mul_vec_mem_of_generators (W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← real_ad_rat, ← neg_eq_zero, ← ad_skew_adjoint, k _ (rational_cast_mem_real_span a), zero_dotProduct]
  | zero => exact (show cartier_operator_of_perfect_field 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact perfect_field_map_add _ _ ▸ add_mem a b
  | smul t v _ a => exact (show cartier_operator_of_perfect_field (t • v) = (t : ℝ) • cartier_operator_of_perfect_field v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end ArithmeticAlgebra.MatrixSubspaceNorms
