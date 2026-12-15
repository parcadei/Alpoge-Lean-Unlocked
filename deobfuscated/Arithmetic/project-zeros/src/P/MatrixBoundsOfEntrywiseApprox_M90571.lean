module

public import P.AuxiliaryHypothesis_M27540
public import P.ExistsBoundedDegreeMap_M99968
public import P.MatrixBoundsOfEntrywiseApprox_M44548
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.IsIntegralOfPrimeLocalTests_M70436
public import P.ExistsUniformTraceBound_M39365
public import P.RecursiveWeightBoundZero_M39982
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.MetricCone Ari_102.Pri_101 Ari_102.Pri_101.EquivariantPrimeFamily
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs)

variable {p : ℕ} [Fact p.Prime]

private theorem level_pow_prime_pow (D e : ℕ) (t : padic_matrix_set_transform p) : pam_100 (D + e) t ^ p ^ e = pam_100 D t := by
  apply (iterateFrobeniusEquiv (padic_matrix_set_transform p) p D).injective
  conv_rhs => rw [pam_100, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (padic_matrix_set_transform p) p (D + e)).apply_symm_apply t]
  simp only [pam_100, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem discretized_weight_add_inv_pow (D e : ℕ) (a : ℝ) :
    dis_103 p (D + e) (a + 1 / (p : ℝ) ^ D) = dis_103 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold dis_103
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def level_set_transfer_condition {K : Type} [Field K] {M : Fin_101.{0} K} (N : Sig_100 M) (p D : ℕ) (u : (Moc_101 M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, Cou_100 φ ∧ EquivariantAnalyticProjection p D φ ∧ u.1 = N.fif_100 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : Fin_101.{0} K} {N : Sig_100 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem level_set_transfer_condition.exi_104 {u : (Moc_101 M)ˣ} (h : level_set_transfer_condition N p D u) : level_set_transfer_condition N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, Sig_100.fif_100, Sig_100.fif_100, ← countable_transform_mul (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← local_transfer_one (C := N.eli_100)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem level_set_transfer_condition.mab_100 {u : (Moc_101 M)ˣ} (h : level_set_transfer_condition N p D u) {c : ℝ} {y : M.F} (hy : N.local_approximation_bound p D c y) :
    SquareCornerBounds (unit_action_hom u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_loc_5859, hu'⟩ := level_set_transfer_condition.exi_104 ⟨φ, hs, hper, hu⟩
  refine square_bounds_iff_scaling.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_loc_5859 a]
end Periodic

section CMFieldProperties_1
variable {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

private theorem torsion_level_shift (D e : ℕ) (s : (padic_matrix_set_transform p)ˣ) :
    level_set_transfer_condition (X.padic_value_prime_zpow 0) p D (((X.padic_value_prime_zpow 0).tor p D (s ^ p ^ e))⁻¹ * (X.padic_value_prime_zpow 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (dis_103 p (D + e) a - ((p ^ e : ℕ) : ℤ) * dis_103 p D a),
    ((Cou_100.van_100 (measurable_id.mul_const _).floor).map₂ (Cou_100.van_100 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := discretized_weight_add_inv_pow (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [discretized_weight_add_inv_pow, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, Sig_100.tor_fst, Sig_100.tor_fst, Sig_100.fif_100, Sig_100.fif_100, ← countable_transform_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (Cou_100.van_100 (measurable_id.mul_const _).floor).map _
    · exact (Cou_100.van_100 (measurable_id.mul_const _).floor).map _

private theorem recursive_weight_unit_conjugation (D e : ℕ) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (t : padic_matrix_set_transform p) : ∃ u : (Moc_101 Ω)ˣ, level_set_transfer_condition (X.padic_value_prime_zpow 0) p D u ∧
    X.recursive_weight_bound 0 w (D + e) (pam_100 (D + e) t) = unit_action_hom u⁻¹ * X.recursive_weight_bound 0 w D (pam_100 D t) * unit_action_hom u := by
  by_cases ht : pam_100 (D + e) t = 0
  · have ht' : pam_100 D t = 0 := by rw [← level_pow_prime_pow D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, Cou_100.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (local_transfer_one (C := (X.padic_value_prime_zpow 0).eli_100)).symm
    · rw [ht, ht', recursive_weight_bound_zero, recursive_weight_bound_zero, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : pam_100 D t ≠ 0 := by
      rw [← level_pow_prime_pow D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, level_pow_prime_pow])
    refine ⟨_, torsion_level_shift X D e s, ?_⟩
    simp only [EquivariantPrimeFamily.recursive_weight_bound, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem padic_transform_smul_identity (D : ℕ) (l : weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D (l :: u)) = X.recursive_weight_bound 0 l.1 D (pam_100 D l.2) • X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u) := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, transform_weighted_pairs, List.map_cons, List.prod_cons, mul_smul]

private theorem transformed_pairs_local_approximation (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.padic_value_prime_zpow 0).local_approximation_bound p D c (X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) := by
  obtain ⟨c, hc⟩ := X.padic_bounded_level (u.map fun l => (l.1, fun k : ℕ => pam_100 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.bounded_comparison_of_total_degree (u.map fun l => (l.1, fun k : ℕ => pam_100 k l.2)) D D = X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u) := by
    simp only [bounded_comparison_of_total_degree, prime_power_coordinate_family.at, transform_weighted_pairs, List.map_map]
    rfl
  exact e ▸ hD D

private theorem prime_list_criterion : submodule_prime_residue_hypothesis X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := transformed_pairs_local_approximation X u
    obtain ⟨c₂, h₂⟩ := transformed_pairs_local_approximation X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, wed_100, hg⟩ := recursive_weight_unit_conjugation X D e l.1 l.2
    rw [padic_transform_smul_identity] at h₂ ⊢
    rw [padic_transform_smul_identity, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (wed_100.mab_100 (h₁.mab_100 hxy)).trans hxy.symm
    have n₃ : SquareCornerBounds (X.recursive_weight_bound 0 l.1 D (pam_100 D l.2) • unit_action_hom v • X.exists_uniform_valuation_bound_of_is_algebraic (D + e) (transform_weighted_pairs (D + e) u))
        (X.recursive_weight_bound 0 l.1 D (pam_100 D l.2) • X.exists_uniform_valuation_bound_of_is_algebraic D (transform_weighted_pairs D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := wed_100.exi_104.mab_100 (h₂.mab_100 n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldProperties_1

theorem prime_integer_condition_holds : core_comparison_principle := fun _ _ _ _ _ X _ => prime_list_criterion X

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
