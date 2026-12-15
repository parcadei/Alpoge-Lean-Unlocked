module

public import P.SignedLevelRealization_M88912
public import P.FiltrationEstimateOfIndep_M32113
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.DisjointAverageNormDistBounds_M28661
public import P.SquareCornerBounds_M94311
public import P.SmulEqLeftMulMatrix_M44585
public import P.ExistsBoundAfterMatrixMap_M75375
public import P.ExistsUniformTraceBound_M39365

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace signed_level_prime_residue_bound

section Lattice
variable {L : Type} [CompleteValuedLattice L]

theorem automorphism_smul_comm (e : lattice_automorphism_subgroup L) (t : ℝ≥0) (x : Mri_100 L) : e • (t • x) = t • (e • x) :=
  Mri_100.filtration_map_smul_1 _ _ _ t x

theorem lattice_automorphism_smul_zero (e : lattice_automorphism_subgroup L) : e • (0 : Mri_100 L) = 0 :=
  Mri_100.order_transfer_zero _ _ _

theorem character_sum_equivariant (e : lattice_automorphism_subgroup L) {σ : Type} (s : Finset σ) (x : σ → Mri_100 L) :
    e • PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s x = PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s fun α => e • x α := by
  simp only [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum]
  induction s.toList with
  | nil => exact lattice_automorphism_smul_zero e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [lattice_automorphism_subgroup.smul_metric_cone_box, ih]

theorem square_corner_bounds_smul {x y : Mri_100 L} {c : ℝ} (h : SquareCornerBounds x y c) (t : ℝ≥0) : SquareCornerBounds (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Mri_100.smul_eq_left_mul_matrix, Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_zero, Mri_100.weighted_scale_zero, NNReal.coe_zero, zero_mul]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht, key]
      exact h.1 _
    · rw [Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht, key]
      exact h.2 _

theorem polar_cone_family_bound {σ : Type} (s : Finset σ) {x y : σ → Mri_100 L} {c : ℝ} (h : ∀ α, SquareCornerBounds (x α) (y α) c) :
    SquareCornerBounds (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s x) (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s y) (s.card * c) := by
  have lists : ∀ l : List σ, SquareCornerBounds ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using SquareCornerBounds.exists_root_reflection_matrix (0 : Mri_100 L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum, Finset.length_toList] using lists s.toList
end Lattice

section IndexedClassPresentation
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem witt_invariant_eq_sum (r : A → witt_vector_ring p) (n : ℕ) : witt_family_invariant r n = ∑ k, if split_two_indices A k = n then r k else 0 := by
  unfold witt_family_invariant
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem eval_single_basis (r : A → witt_vector_ring p) (k : A) : witt_family_invariant r (split_two_indices A k) = r k := by
  rw [witt_invariant_eq_sum, Finset.sum_eq_single k (fun k' _ hk' => by simp [(split_two_indices A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem coeff_eq_zero_of_not_index (r : A → witt_vector_ring p) {n : ℕ} (hn : ∀ k, split_two_indices A k ≠ n) : witt_family_invariant r n = 0 := by
  rw [witt_invariant_eq_sum]
  simp [hn]

theorem indexed_weight_ne_zero (k : A) : split_two_indices A k ≠ 0 := by
  simp [split_two_indices]

theorem witt_invariant_teichmuller_mul [DecidableEq A] {σ : Type} (l : A) (t : (padic_matrix_set_transform p)ˣ) (w : Matrix σ A (witt_vector_ring p)) (α : σ) :
    witt_family_invariant (scale_witt_column l t w α) = (witt_family_invariant (w α)).update (split_two_indices A l)
      (WittVector.teichmuller p (t : padic_matrix_set_transform p) * witt_family_invariant (w α) (split_two_indices A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, split_two_indices A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [eval_single_basis, (split_two_indices A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [scale_witt_column]
    · simp [scale_witt_column, hk]
  · push Not at hn
    rw [coeff_eq_zero_of_not_index _ hn, coeff_eq_zero_of_not_index _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem lifted_basis_row_admissible {σ : Type} {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) (α : σ) :
    (witt_family_invariant (w α)).admissible_residue := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨split_two_indices A l, by rw [eval_single_basis]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem lifted_basis_scale_column [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (padic_matrix_set_transform p)ˣ) {w : Matrix σ A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (scale_witt_column l t w) := by
  let f : (A → padic_matrix_set_transform p) →ₗ[padic_matrix_set_transform p] (A → padic_matrix_set_transform p) :=
    { toFun := fun v k => if k = l then (t : padic_matrix_set_transform p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have prime_bound_of_valuation_reduction := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using prime_bound_of_valuation_reduction
    · simpa [f, hk] using prime_bound_of_valuation_reduction
  have exists_complementary_rank_minor : (fun α k => (scale_witt_column l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scale_witt_column, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scale_witt_column, hk]
  unfold IntegralDifferentialBasis
  rw [exists_complementary_rank_minor]
  exact hw.map' f ker
end IndexedClassPresentation

end signed_level_prime_residue_bound

open signed_level_prime_residue_bound in
theorem prime_residue_bound_holds_2 : signed_level_prime_residue_bound := by
  intro h_arg_5168 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l int_109 hg0 hgh h_loc_15986 σ _ w a t hw
  set H := equivariant_action_of_compatibility m Z with h_arg_11003
  have hH := h_arg_5168 p m Z int_109
  let B : Matrix σ A (witt_vector_ring p) → R.Ω.F := fun u => PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
    PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (witt_family_invariant (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have height_cons_one_le_sum : ∀ r : A → witt_vector_ring p, witt_family_invariant r 0 = 0 := fun r => coeff_eq_zero_of_not_index r fun k => indexed_weight_ne_zero k
  have term : ∀ u : Matrix σ A (witt_vector_ring p), IntegralDifferentialBasis u → ∀ α (j : Fin (m + 1)),
      H • induced_element_map R.hφ (R.Λ.line (witt_family_invariant (u α)) ((j : ℕ) + 1)) =
        h • induced_element_map R.hφ (R.X.a g • R.Λ.line (witt_family_invariant (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.finsupp_eq g _ _ (height_cons_one_le_sum _) (lifted_basis_row_admissible hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (height_cons_one_le_sum _) (lifted_basis_row_admissible hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, split_two_indices A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, h_loc_15986 k]
    · push Not at hk
      exact absurd (coeff_eq_zero_of_not_index _ hk) hn
  have expand : ∀ u : Matrix σ A (witt_vector_ring p), IntegralDifferentialBasis u →
      theta_residue_matrix R Z u a = induced_element_map (R.hφ.comp (W.ratio_multiplier_eq h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • induced_element_map R.hφ (R.X.a g • B u)
    simp only [B, character_sum_equivariant, automorphism_smul_comm]
    show induced_element_map (W.ratio_multiplier_eq H) _ = induced_element_map (W.ratio_multiplier_eq h) (induced_element_map R.hφ _)
    simp only [PrimeLocalAnalysis.map_finset_sum_character_1, Fin_101.map_cone_smul]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (auxiliary_matrix_minor : ℕ) (s : (padic_matrix_set_transform p)ˣ) (Y : R.Ω.F),
      unit_action_hom ((signed_level_realization R h g (split_two_indices A l)).tor p auxiliary_matrix_minor s) • induced_element_map (R.hφ.comp (W.ratio_multiplier_eq h)) (R.X.a g • Y) =
        induced_element_map (R.hφ.comp (W.ratio_multiplier_eq h)) (R.X.a g • (unit_action_hom ((R.X.padic_value_prime_zpow (split_two_indices A l)).tor p auxiliary_matrix_minor s) • Y)) := by
    intro auxiliary_matrix_minor s Y
    have field_tower_polynomial_criterion : signed_level_realization R h g (split_two_indices A l) =
        Sig_100.map (R.hφ.comp (W.ratio_multiplier_eq h)) (R.X.translate_level_set g (R.X.padic_value_prime_zpow (split_two_indices A l))) := rfl
    rw [field_tower_polynomial_criterion, ← Sig_100.map_104 _ (R.hφ.comp (W.ratio_multiplier_eq h)), ← induced_map_units_smul, smul_smul, ← R.X.torsion_action_translate, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), filtration_converges_at_prime p
      (fun auxiliary_matrix_minor => unit_action_hom ((R.X.padic_value_prime_zpow (split_two_indices A l)).tor p auxiliary_matrix_minor (transform_padic_unit auxiliary_matrix_minor t)) •
        R.Λ.line (witt_family_invariant (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (witt_family_invariant (scale_witt_column l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [witt_invariant_teichmuller_mul]
    exact R.Λ.prime_component_eq_1 _ t _ _ (indexed_weight_ne_zero l) (height_cons_one_le_sum _) (lifted_basis_row_admissible hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set fin_100 : ℝ := ∑ i, (a i : ℝ) with h_measurable_7
  have analytic_geometry : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ fin_100 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (fin_100 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with auxiliary_matrix_minor hD
  have h_loc_2611 : (0 : ℝ) < (p : ℝ) ^ auxiliary_matrix_minor := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ auxiliary_matrix_minor := div_nonneg analytic_geometry h_loc_2611.le
  rw [expand w hw, expand _ (lifted_basis_scale_column l t hw), pull]
  refine (square_corner_bounds_map_iff _).2 (SquareCornerBounds.smul _ ?_)
  simp only [B, character_sum_equivariant, automorphism_smul_comm]
  have inner : ∀ α, SquareCornerBounds
      (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (unit_action_hom ((R.X.padic_value_prime_zpow (split_two_indices A l)).tor p auxiliary_matrix_minor (transform_padic_unit auxiliary_matrix_minor t)) • R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1)))
      (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (witt_family_invariant (scale_witt_column l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (fin_100 * (C / (p : ℝ) ^ auxiliary_matrix_minor))) := by
    intro α
    refine polar_cone_family_bound _ fun j => ?_
    refine (square_corner_bounds_smul ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) h_loc_2611.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (polar_cone_family_bound _ inner).mono (le_of_eq ?_)
  ring

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
