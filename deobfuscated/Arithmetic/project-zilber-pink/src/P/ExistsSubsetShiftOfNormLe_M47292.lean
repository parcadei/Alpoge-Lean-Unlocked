module
public import P.ExistsRightInverseMinorBound_M48473
public import P.DirectionalSuccMul_M00841
public import P.MapAevalEqZeroOfKerLe_M75935

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

theorem event_measure_mono_3 {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem measure_finset_union_le_sum (s : Finset ℕ) (A : ℕ → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, thi_100 (A k) := by
  unfold thi_100
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem mod_mul_div (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem exists_subset_shift_of_norm_le {j : ℕ} (hj : j < L.N) : ∃ g : residue_coordinate_space,
    (∀ k < L.n, prime_power_lift_condition_reindex g (L.X k) = valuation_of_directional_difference (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω)) ∧
      prime_power_lift_condition_reindex g L.Z = L.hypersurface_coefficient_family j := by
  let V' : characteristic_locus → L.finite_family_type × L.chart_residue_index := fun ω =>
    ((fun k : Fin L.n => valuation_of_directional_difference (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω) ω), L.hypersurface_coefficient_family j ω)
  have hV := L.uniform_integral_lift_pair
  have hV' : siegel_uniformization_1 V' := by
    obtain ⟨hE, -, hi⟩ := uniform_pair_iff.mp (L.uniform_parameter_triple hj)
    have := (Indep.finite_polynomial_system_estimate hE hi fun r : L.residue_parameter_type => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.chart_residue_index))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (FiniteMeasureModels.uniformizations_equivalent hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : characteristic_locus → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω

theorem int_cast_scale_factorization : (L.s : ℤ) = (L.map_aeval_eq_zero_of_ker_le : ℤ) * (L.q₀ : ℤ) := by
  have := L.one_le_b
  simp only [s, map_aeval_eq_zero_of_ker_le]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem scale_pow_mul_modulus_pow {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ k := by
  rw [L.int_cast_scale_factorization, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem initial_modulus_eq : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.residue_set_size : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.one_le_b; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, residue_set_size]
  rw [he, pow_add]
  push_cast
  ring

theorem residue_reindex_of_coordinate_agreement {j : ℕ} {g : residue_coordinate_space} (hg : (∀ k < L.n, prime_power_lift_condition_reindex g (L.X k) = valuation_of_directional_difference (L.X k) (L.V j k)) ∧ prime_power_lift_condition_reindex g L.Z = L.hypersurface_coefficient_family j)
    (ω : characteristic_locus) (hω : ∀ k ∈ Finset.range L.n, exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X k) (L.V j k)) ω = exists_uniform_adjoint_residual_bound (L.X k) ω + L.V j k ω) :
    prime_power_lift_condition_reindex g (fun ω => L.exi_138 0 ω / (L.q₀ : ℤ) ^ L.n) ω = exists_uniform_adjoint_residual_bound (L.upper_half_plane_quadruple j) ω := by
  have tan_101 : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.map_aeval_eq_zero_of_ker_le : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : exists_uniform_adjoint_residual_bound (L.X k) (g.1.symm ω) = exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X k) (L.V j k)) ω := by
      simp only [exists_uniform_adjoint_residual_bound]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.scale_pow_mul_modulus_pow (Finset.mem_range.mp hk).le]
    ring
  have int_109 : exists_uniform_adjoint_residual_bound L.Z (g.1.symm ω) = exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [exists_uniform_adjoint_residual_bound]
    rw [← h1]
    rfl
  show L.exi_138 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, int_109]
    have hs := L.scale_pow_mul_modulus_pow (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * exists_uniform_adjoint_residual_bound (L.X k) ω with h_loc_14994
  have h_loc_11791 : (0 : ℤ) < (L.residue_set_size : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.residue_set_size)
  have lhs : L.exi_138 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω)) % (L.residue_set_size : ℤ) := by
    rw [L.residual_reduction_last, hsum, L.initial_modulus_eq, mod_mul_div _ (pow_pos tan_101 _) h_loc_11791,
      Int.add_mul_ediv_left _ _ (pow_pos tan_101 _).ne']
  have hW : L.integer_index (L.IntegralMatrixLift ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold integer_index
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * exists_uniform_adjoint_residual_bound (L.X i) ω) L.n
  have rhs : exists_uniform_adjoint_residual_bound (L.upper_half_plane_quadruple j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω)) % (L.residue_set_size : ℤ) := by
    show (((L.upper_half_plane_quadruple j ω).val : ℕ) : ℤ) = _
    rw [show L.upper_half_plane_quadruple j ω = ((L.integer_index (L.IntegralMatrixLift ω) + L.ρ * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω : ℤ) :
      ZMod L.residue_set_size) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem admissible_pair_error_le_inv {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X k) (L.V j k)) ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨h_loc_4551, -, hi⟩ := uniform_pair_iff.mp L.uniformization_joint_lift
  have hU : siegel_uniformization_1 (L.X k) := (joint_iff_marginals_and_independence.mp h_loc_4551).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [OrthogonalParitySystem, Prod.mk.injEq] at this
    simp only [V, exists_uniform_adjoint_residual_bound, this.1]
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have h_mem_1226 : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := adjoint_residual_range (L.admissible_parameter_pair j) ω
    have h0 : (0 : ℝ) ≤ (exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg h_mem_1226.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg h_mem_1226.le _)
  refine (measure_lift_add_error_le hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.one_le_b; omega)
  have h3 := L.residue_eq_2
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos h_mem_1226 _) (by push_cast; exact pow_pos h_mem_1226 _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega)

theorem reindexed_residue_error {j : ℕ} (hj : j < L.N) {g : residue_coordinate_space}
    (hg : (∀ k < L.n, prime_power_lift_condition_reindex g (L.X k) = valuation_of_directional_difference (L.X k) (L.V j k)) ∧ prime_power_lift_condition_reindex g L.Z = L.hypersurface_coefficient_family j) :
    thi_100 (fun ω => prime_power_lift_condition_reindex g (fun ω => L.exi_138 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ exists_uniform_adjoint_residual_bound (L.upper_half_plane_quadruple j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : thi_100 (fun ω => prime_power_lift_condition_reindex g (fun ω => L.exi_138 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ exists_uniform_adjoint_residual_bound (L.upper_half_plane_quadruple j) ω) ≤
      thi_100 (fun ω => ∃ k ∈ Finset.range L.n, exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X k) (L.V j k)) ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + L.V j k ω) := by
    refine event_measure_mono_3 fun ω eva_108 => ?_
    by_contra hno
    push_neg at hno
    exact eva_108 (L.residue_reindex_of_coordinate_agreement hg ω hno)
  refine h1.trans ((measure_finset_union_le_sum _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X k) (L.V j k)) ω ≠ exists_uniform_adjoint_residual_bound (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.admissible_pair_error_le_inv hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem exists_flat_measure_of_even_prime_power : ∃ (g : ℕ → residue_coordinate_space) (Y : ℕ → characteristic_locus → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, prime_power_lift_condition_reindex (g j) (L.X k) =
        valuation_of_directional_difference (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω)) ∧ prime_power_lift_condition_reindex (g j) L.Z = L.hypersurface_coefficient_family j) ∧
      siegel_uniformization_1 (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, thi_100 (fun ω => prime_power_lift_condition_reindex (g j) (fun ω => L.exi_138 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ exists_uniform_adjoint_residual_bound (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : residue_coordinate_space, j < L.N →
      (∀ k < L.n, prime_power_lift_condition_reindex g (L.X k) = valuation_of_directional_difference (L.X k) (L.V j k)) ∧ prime_power_lift_condition_reindex g L.Z = L.hypersurface_coefficient_family j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.exists_subset_shift_of_norm_le hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.upper_half_plane_quadruple, fun j hj => hg j hj, L.uniform_upper_half_plane_family, fun j hj => L.reindexed_residue_error hj (hg j hj)⟩

end PrimeBoundParameters
end com_125
