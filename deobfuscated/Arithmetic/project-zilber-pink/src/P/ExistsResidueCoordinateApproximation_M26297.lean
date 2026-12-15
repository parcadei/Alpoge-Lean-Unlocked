module
public import P.UniformBasisCoordinates_M47120
public import P.ExistsUniformizationErrorSequence_M04924

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

def residue_coordinate_with_fallback {NoetherianSetSystem : ℕ} (T : characteristic_locus → ZMod NoetherianSetSystem) (j : ℕ) : characteristic_locus → ℤ := if j < L.n then exists_uniform_adjoint_residual_bound (L.X j) else exists_uniform_adjoint_residual_bound T

def prime_power_coordinates : characteristic_locus → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def residue_sample : characteristic_locus → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))

theorem uniform_indep_residue_families : siegel_uniformization_1 L.prime_power_coordinates ∧ siegel_uniformization_1 L.residue_sample ∧ Indep L.prime_power_coordinates L.residue_sample :=
  uniform_pair_iff.mp L.eventually_norm_sub_fderiv_le_second_variable

theorem uniform_coordinate_1 {j : ℕ} (hj : j < L.n) : siegel_uniformization_1 (L.X j) :=
  ((joint_iff_marginals_and_independence (E := fun k : Fin L.n => L.X k)).mp L.uniform_indep_residue_families.1).1 ⟨j, hj⟩

theorem uniform_noise : siegel_uniformization_1 L.Z :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))) L.uniform_indep_residue_families.2.1

theorem uniform_remainder_1 : siegel_uniformization_1 L.R :=
  FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))
    (FiniteMeasureModels.uniformization_right (E := L.Z) L.uniform_indep_residue_families.2.1)

theorem uniform_joint_residue : siegel_uniformization_1 (exi_114 L.prime_power_coordinates L.Z) :=
  uniform_pair_iff.mpr ⟨L.uniform_indep_residue_families.1, L.uniform_noise,
    L.uniform_indep_residue_families.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem uniform_joint_remainder : siegel_uniformization_1 (exi_114 L.prime_power_coordinates L.R) :=
  uniform_pair_iff.mpr ⟨L.uniform_indep_residue_families.1, L.uniform_remainder_1,
    L.uniform_indep_residue_families.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def split_residue_tail {NoetherianSetSystem : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod NoetherianSetSystem →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod NoetherianSetSystem) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjective_residue_coordinate {NoetherianSetSystem : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.split_residue_tail (NoetherianSetSystem := NoetherianSetSystem) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [split_residue_tail, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem indep_coordinate_future {NoetherianSetSystem : ℕ} [NeZero NoetherianSetSystem] (T : characteristic_locus → ZMod NoetherianSetSystem) (hT : siegel_uniformization_1 (exi_114 L.prime_power_coordinates T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.residue_coordinate_with_fallback T j) (integer_coordinate_tail (L.n + 1) (L.residue_coordinate_with_fallback T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := siegel_uniformization_1.comp hT (prime_condition_of_surjective (L.split_residue_tail j hjn) (L.surjective_residue_coordinate j hjn))
    have hI := (uniform_pair_iff.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [residue_coordinate_with_fallback, if_pos hjn, exists_uniform_adjoint_residual_bound]
      simp only [Function.comp, split_residue_tail, AddMonoidHom.coe_mk, ZeroHom.coe_mk, exi_114, prime_power_coordinates] at h
      rw [h]
    · simp only [Function.comp, split_residue_tail, AddMonoidHom.coe_mk, ZeroHom.coe_mk, exi_114, prime_power_coordinates,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [integer_coordinate_tail, residue_coordinate_with_fallback]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [exists_uniform_adjoint_residual_bound]
        rw [this]
      · rw [if_neg hlt]
        simp only [exists_uniform_adjoint_residual_bound, h2]
  · have hloc : Loc (L.residue_coordinate_with_fallback T j) := by
      simp only [residue_coordinate_with_fallback, if_neg hjn]
      exact Loc.comp (FiniteMeasureModels.uniformization_right hT).1 (fun x : ZMod NoetherianSetSystem => ((x.val : ℕ) : ℤ))
    exact (ResidueSums.indep_const_of_loc hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem terminal_index_eq_residue : L.exi_138 L.n = exists_uniform_adjoint_residual_bound L.Z := by
  simp [exi_138, recursive_residue_lift_1]

theorem small_terminal_eq_top (top : characteristic_locus → ℤ) : L.small top L.n = top := by
  simp [small, backward_lift]

theorem base_le_orbit_bound (k : ℕ) : (L.B₀ : ℝ) ≤ L.MonotoneOrbitBounds k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem base_pos : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem exists_residue_coordinate_approximation {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : characteristic_locus → (Fin (L.n + 1) → ZMod m), siegel_uniformization_1 E ∧
      thi_100 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ derivation_residue_set m (L.integral_coordinate_family k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := exists_uniformization_error_sequence L.n k m hk (L.s : ℤ) 1 (L.residue_coordinate_with_fallback L.Z) (L.integral_coordinate_family k)
    (fun j => if j < L.n then (m : ℝ) / L.MonotoneOrbitBounds j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.MonotoneOrbitBounds j, inferInstance, L.X j, L.uniform_coordinate_1 hjn, by simp [residue_coordinate_with_fallback, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.uniform_noise, by simp [residue_coordinate_with_fallback, hjn], by simp [hjn]⟩)
    (fun j hj => L.indep_coordinate_future L.Z L.uniform_joint_residue hj)
    (fun j hj => by simp [integral_coordinate_family, residue_coordinate_with_fallback, hj, show j < L.n by omega])
    (fun analytic_bound_of_normalizer_reduction => by simp [integral_coordinate_family, residue_coordinate_with_fallback, show ¬ L.n < k by omega, terminal_index_eq_residue])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (ResidueSums.frame_matrix_congr fun ω => ?_)) (L.minor_average_bound hjn)
      have e1 : L.integral_coordinate_family k j = L.exi_138 j := by simp [integral_coordinate_family, show ¬ j < k by omega]
      have e2 : L.residue_coordinate_with_fallback L.Z j = exists_uniform_adjoint_residual_bound (L.X j) := by simp [residue_coordinate_with_fallback, hjn]
      have spe_100 : (if j + 1 = L.n then (1 : ℤ) * L.integral_coordinate_family k L.n ω else L.integral_coordinate_family k (j + 1) ω) =
          L.exi_138 (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [integral_coordinate_family, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [integral_coordinate_family, show ¬ j + 1 < k by omega]
      rw [e1, e2, spe_100])
  refine ⟨E, h_loc_22855, le_trans h_loc_18923 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.MonotoneOrbitBounds j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.base_pos (L.base_le_orbit_bound j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem exists_distinct_coordinate_mismatch {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : characteristic_locus → (Fin (L.n + 1) → ZMod m), siegel_uniformization_1 E ∧
      thi_100 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ derivation_residue_set m (L.integral_prime_coordinate c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := exists_uniformization_error_sequence L.n k m hk (L.q₀ : ℤ) c (L.residue_coordinate_with_fallback L.R) (L.integral_prime_coordinate c k)
    (fun j => if j < L.n then (m : ℝ) / L.MonotoneOrbitBounds j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.MonotoneOrbitBounds j, inferInstance, L.X j, L.uniform_coordinate_1 hjn, by simp [residue_coordinate_with_fallback, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.uniform_remainder_1, by simp [residue_coordinate_with_fallback, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.indep_coordinate_future L.R L.uniform_joint_remainder hj)
    (fun j hj => by simp [integral_prime_coordinate, residue_coordinate_with_fallback, hj, show j < L.n by omega])
    (fun analytic_bound_of_normalizer_reduction => by simp [integral_prime_coordinate, residue_coordinate_with_fallback, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (ResidueSums.frame_matrix_congr fun ω => ?_)) (L.adjoint_residual_sum_le_inv hc hjn)
      have e1 : L.integral_prime_coordinate c k j = L.small (L.witt_root_polynomial_bounds c) j := by
        simp [integral_prime_coordinate, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.residue_coordinate_with_fallback L.R j = exists_uniform_adjoint_residual_bound (L.X j) := by simp [residue_coordinate_with_fallback, hjn]
      have spe_100 : (if j + 1 = L.n then c * L.integral_prime_coordinate c k L.n ω else L.integral_prime_coordinate c k (j + 1) ω) =
          L.small (L.witt_root_polynomial_bounds c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, small_terminal_eq_top]
          simp [integral_prime_coordinate, witt_root_polynomial_bounds, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [integral_prime_coordinate, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, spe_100])
  refine ⟨E, h_loc_22855, le_trans h_loc_18923 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.MonotoneOrbitBounds i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.base_pos (L.base_le_orbit_bound i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end PrimeBoundParameters
end com_125
