import P.NormalizedWeightCoordinates_M02694

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.descends_to_subfield
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : LocalMatrixApproximation p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} {γ g : S.G} {x : S.Λ} {r : ℝ}
  {N : Subgroup S.G}
theorem analytic_composition_bound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem ad_sq_sub_two_i_smul_ad_eq_zero : (0 : ℝ) < p := one_pos.trans analytic_composition_bound
theorem valuation_matrix_aeval (g h : S.G) (x : S.Λ) : S.a (g * h) x = S.a g (S.a h x) := by rw [map_mul]; rfl
theorem determinant_equations_of_local_bounds (x : S.Λ) : S.a 1 x = x := by rw [map_one]; rfl
theorem norm_sub_le_of_ultrametric {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a‖ ≤ r) (h' : ‖b‖ ≤ r) : ‖a - b‖ ≤ r :=
  (sub_eq_add_neg a b).symm ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg b).trans_le h'))
theorem nonarchimedean_sum_le_of_forall_le {ι : Type} {s : Finset ι} {f : ι → S.Λ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg tendsto_inv_pow_at_top_zero fun i _ => h i
def subalgebra_compatibility (p : ℕ) [Fact p.Prime] : Prop := ∀ z w : ℚ_[p], ‖z - 1‖ < 1 → z ≠ 1 → ‖w - 1‖ ≤ ‖z - 1‖ → ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
theorem den (eta_100 : padic_matrix_power_linearization_and_density) (h : 2 < p) : subalgebra_compatibility p := fun z w a b c ε d =>
  (eta_100 p ⟨ℚ_[p], Unit, 1, 1, ∅⟩ Empty 1 z (inferInstanceAs (CompleteSpace ℚ_[p])) h (fun i => i.elim) a b).2 w ε c d
def exi_103 (S : LocalMatrixApproximation p) (g : S.G) : ℚ_[p] := (S.χ g : ℤ_[p])
theorem oscillation_map_pow (k : ℕ) : exi_103 S (γ ^ k) = exi_103 S γ ^ k := by simp [exi_103]
theorem eval_eq_theta_product_ratio (g : S.G) : S.z g = exi_103 S g - 1 := rfl
theorem oscillation_bound_ne_zero (h : S.χ γ ≠ 1) : exi_103 S γ ≠ 1 := fun e => h (Units.ext (Subtype.ext e))
def WeightedIrreducibilityBounds (S : LocalMatrixApproximation p) : AddSubgroup S.Λ where
  carrier := {x | ∃ ε : ℝ, 0 < ε ∧ ∀ g, ‖S.z g‖ ≤ ε → S.a g x = x}
  zero_mem' := ⟨1, one_pos, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨_, lt_min a a', fun g h => by
    rw [map_add, b g (h.trans (min_le_left _ _)), b' g (h.trans (min_le_right _ _))]⟩
  neg_mem' := fun ⟨ε, a, b⟩ => ⟨ε, a, fun g h => by rw [map_neg, b g h]⟩
theorem WeightedIrreducibilityBounds.projection_sum_smul_eq_self (h : x ∈ WeightedIrreducibilityBounds S) : S.ThetaLevelHypotheses S.χ.ker x := fun g u => h.elim fun _ b => b.2 g (by
  rw [LocalMatrixApproximation.z, MonoidHom.mem_ker.1 u]; simpa using b.1.le)
def polar_bilinear_form (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) (r : ℝ) : AddSubgroup S.Λ :=
  .closure {w | ∃ c ∈ A, ∃ j i, S.ThetaLevelHypotheses ⊤ c ∧ ‖c‖ ≤ r ∧ w = c * ζ j ^ i}
theorem smul_mem_polar_bilinear_form (c : ℚ_[p]) {r' : ℝ} (e : ‖c‖ * r ≤ r') (h : x ∈ polar_bilinear_form ζ A r) : c • x ∈ polar_bilinear_form ζ A r' :=
  (AddSubgroup.closure_le ((polar_bilinear_form ζ A r').comap (DistribSMul.toAddMonoidHom S.Λ c))).2 (by
    rintro _ ⟨d, a, j, i, f, n, rfl⟩
    exact AddSubgroup.subset_closure ⟨c • d, A.smul_mem a c, j, i, fun g u => by rw [map_smul, f g u],
      (norm_smul c d).trans_le ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans e), (smul_mul_assoc c d _).symm⟩) h
def trdeg_of_independent_coordinate_polynomials (N : Subgroup S.G) (x : S.Λ) : S.Λ := ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x
theorem quotient_representative_action_eq (h : S.ThetaLevelHypotheses (N ⊓ S.χ.ker) x) (u : S.χ.ker) : S.a (u : S.χ.ker ⧸ N.subgroupOf S.χ.ker).out.1 x = S.a u.1 x := by
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf S.χ.ker) u
  rw [e, Subgroup.coe_mul, valuation_matrix_aeval, h n.1.1 ⟨n.2, n.1.2⟩]
theorem theta_level_hypotheses_mul {y : S.Λ} (h : S.ThetaLevelHypotheses N x) (h' : S.ThetaLevelHypotheses N y) : S.ThetaLevelHypotheses N (x * y) := fun g u => by rw [map_mul, h g u, h' g u]

variable (T : S.PadicIsometricAction ζ A)
include T
theorem matrix_reduction_of_auxiliary_bounds (g : S.G) : Continuous (S.a g) := (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous
theorem residue_factors_through_zmod (j k : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, (T.definable_coordinate_bounds.2.2 _).1, ih]
theorem arithmeticAction_1 {j n : ℕ} (h : ‖exi_103 S g - n‖ ≤ (p : ℝ) ^ (-j : ℤ)) : S.a g (ζ j) = ζ j ^ n := by
  have o : ζ j ^ p ^ j = 1 := by simpa [T.definable_coordinate_bounds.1] using residue_factors_through_zmod T j 0
  have a := (PadicInt.norm_le_pow_iff_mem_span_pow _ j).2 ((S.χ g).1.appr_spec j)
  have b : ‖(S.χ g).1 - n‖ ≤ (p : ℝ) ^ (-j : ℤ) := h
  have : (S.χ g).1.appr j ≡ n [MOD p ^ j] := (Nat.modEq_iff_dvd).2 (by
    rw [Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
    simpa using norm_sub_le_of_ultrametric a b)
  rw [(T.definable_coordinate_bounds.2.2 j).2.2, pow_eq_pow_mod _ o, this, ← pow_eq_pow_mod _ o]
theorem exists_bounded_orbit (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : x ∈ polar_bilinear_form ζ A r) : x ∈ WeightedIrreducibilityBounds S ∧ ‖x‖ ≤ r ∧ ∀ g, S.a g x ∈ polar_bilinear_form ζ A r := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, a, j, i, f, n, rfl⟩ := h
    exact ⟨⟨_, zpow_pos ad_sq_sub_two_i_smul_ad_eq_zero (-j : ℤ), fun g u => by rw [map_mul, map_pow, f g trivial, arithmeticAction_1 T (n := 1) (by simpa [eval_eq_theta_product_ratio] using u), pow_one]⟩,
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le _ _).trans
        (pow_le_one₀ (norm_nonneg _) (T.definable_coordinate_bounds.2.2 j).2.1))).trans n), fun g => AddSubgroup.subset_closure
      ⟨c, a, j, _, f, n, by rw [map_mul, map_pow, f g trivial, (T.definable_coordinate_bounds.2.2 j).2.2, ← pow_mul]⟩⟩
  | zero => exact ⟨zero_mem _, norm_zero.trans_le tendsto_inv_pow_at_top_zero, fun g => (map_zero (S.a g)).symm ▸ zero_mem _⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2.1 b.2.1),
      fun g => (map_add (S.a g) _ _).symm ▸ add_mem (a.2.2 g) (b.2.2 g)⟩
  | neg _ _ a => exact ⟨neg_mem a.1, (norm_neg _).trans_le a.2.1, fun g => (map_neg (S.a g) _).symm ▸ neg_mem (a.2.2 g)⟩
theorem mem_polar_of_level_bound (a : x ∈ A) (f : S.ThetaLevelHypotheses S.χ.ker x) (n : ‖x‖ ≤ r) : x ∈ polar_bilinear_form ζ A (p ^ 2 * r) := by
  rcases n.eq_or_lt' |>.imp_right id, eq_or_ne x 0 with ⟨-, rfl | z⟩
  · exact zero_mem _
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 z) (analytic_composition_bound (p := p))
  have c0 : (p : ℚ_[p]) ^ (k + 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← inv_smul_smul₀ c0 x]
  refine smul_mem_polar_bilinear_form _ ?_ (T.cyc _ (A.smul_mem a _) (fun g u => by rw [map_smul, f g u]) ?_)
  · rw [norm_inv, Padic.norm_p_zpow, zpow_neg, inv_inv, zpow_add_one₀ ad_sq_sub_two_i_smul_ad_eq_zero.ne', mul_assoc, ← pow_two, mul_comm]
    exact mul_le_mul_of_nonneg_left (shifted_commutator_sandwich_eq_zero.le.trans n) (by positivity)
  · rw [norm_smul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos ad_sq_sub_two_i_smul_ad_eq_zero _)]
    exact mul_106
theorem exists_bounded_local_ideal_expansion {w : S.Λ} (h : w ∈ WeightedIrreducibilityBounds S) (f : S.a γ (S.a γ w - w) = S.a γ w - w) : S.a γ w - w = 0 := by
  obtain ⟨ε, e, h⟩ := h
  obtain ⟨N, n, q⟩ := T.exists_bounded_eliminant_of_invariant_family ε e
  obtain ⟨_, i, -⟩ := T.exists_spanning_field_generators N n
  have k : ∀ k : ℕ, S.a (γ ^ k) w = w + (k : ℚ_[p]) • (S.a γ w - w) := fun k => by
    induction k with
    | zero => rw [pow_zero, determinant_equations_of_local_bounds, Nat.cast_zero, zero_smul, add_zero]
    | succ k ih => rw [pow_succ', valuation_matrix_aeval, ih, map_add, map_smul, f, Nat.cast_succ]; module
  have := k N.index
  rw [h _ (q _ (N.pow_index_mem γ)), left_eq_add] at this
  exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 i.index_ne_zero)
theorem exists_bounded_invariant_averaging (n : N ∈ S.𝒪) : ∃ _ : Fintype (S.χ.ker ⧸ N.subgroupOf S.χ.ker), (∀ x, trdeg_of_independent_coordinate_polynomials N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x) ∧
    (∀ x, ‖trdeg_of_independent_coordinate_polynomials N x‖ ≤ ‖x‖) ∧ ∀ x, S.ThetaLevelHypotheses (N ⊓ S.χ.ker) x → S.ThetaLevelHypotheses S.χ.ker (trdeg_of_independent_coordinate_polynomials N x) ∧ ∀ γ ∈ N, S.a γ (trdeg_of_independent_coordinate_polynomials N x) = trdeg_of_independent_coordinate_polynomials N (S.a γ x) := by
  obtain ⟨nm, i, -⟩ := T.exists_spanning_field_generators N n
  letI := Fintype.ofFinite (S.χ.ker ⧸ N.subgroupOf S.χ.ker)
  have e : ∀ x, trdeg_of_independent_coordinate_polynomials N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x := fun x => finsum_eq_sum_of_fintype _
  refine ⟨this, e, fun x => e x ▸ nonarchimedean_sum_le_of_forall_le (norm_nonneg _) fun c => (T.iso _ x).le, fun x f => ⟨fun g u => ?_, fun γ u => ?_⟩⟩
  · rw [e, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨g, u⟩ : S.χ.ker)) _ _ fun c => ?_
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, quotient_representative_action_eq f, ← valuation_matrix_aeval]
    rfl
  · rw [e, e, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← valuation_matrix_aeval, ← valuation_matrix_aeval, show γ * c.out.1 = c.out.1 * γ * (γ⁻¹ * (c.out.1⁻¹ * γ * c.out.1)) by group, valuation_matrix_aeval _ (_ * _), f _
      (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem u) (nm.conj_mem' _ u _), by simp [MonoidHom.mem_ker]⟩)]
theorem exists_linear_map_of_period_uniformization (f : S.ThetaLevelHypotheses S.χ.ker x) {ε : ℝ} (e : 0 < ε) : ∃ y ∈ A, S.ThetaLevelHypotheses S.χ.ker y ∧ ‖x - y‖ ≤ ε := by
  obtain ⟨y, a, d⟩ := T.cont_diff_at_smul_fderiv_apply.1.exists_dist_lt x (div_pos e (ad_sq_sub_two_i_smul_ad_eq_zero (p := p)))
  obtain ⟨N, n, q⟩ := (T.cont_diff_at_smul_fderiv_apply.2 y a).2
  obtain ⟨_, _, _, α, b, -, t⟩ := T.bas N n
  obtain ⟨evr_100, blm_100, def_100⟩ := b α (.inl rfl)
  obtain ⟨_, t1, t2, matrix_submodule_bound_combined⟩ := exists_bounded_invariant_averaging T n
  refine ⟨trdeg_of_independent_coordinate_polynomials N (α * y), t1 _ ▸ sum_mem fun c _ => (T.cont_diff_at_smul_fderiv_apply.2 _ (mul_mem evr_100 a)).1 _, (matrix_submodule_bound_combined _ (theta_level_hypotheses_mul blm_100 fun g u => q g u.1)).1, ?_⟩
  rw [show x - trdeg_of_independent_coordinate_polynomials N (α * y) = trdeg_of_independent_coordinate_polynomials N (α * (x - y)) by
    refine (congrArg (· - _) ((one_mul x).symm.trans (congrArg (· * x) (show trdeg_of_independent_coordinate_polynomials N α = 1 from t).symm))).trans ?_
    rw [t1, t1, t1, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by rw [mul_sub, map_sub, map_mul _ α x, f _ c.out.2]]
  refine (t2 _).trans ((norm_mul_le _ _).trans ((mul_le_mul def_100 ((dist_eq_norm x y).ge.trans d.le) (norm_nonneg _) ad_sq_sub_two_i_smul_ad_eq_zero.le).trans_eq ?_))
  exact mul_div_cancel₀ _ ad_sq_sub_two_i_smul_ad_eq_zero.ne'
variable (exi_145 : subalgebra_compatibility p) (map_zeta_ratio_inv_action : ‖S.z γ‖ < 1) (z0 : S.χ γ ≠ 1)
include exi_145 map_zeta_ratio_inv_action z0
theorem exists_base_coordinates_of_galois_stable_line (n : N ∈ S.𝒪 ∨ N = ⊤) (u : γ ∈ N) (f : S.ThetaLevelHypotheses (N ⊓ S.χ.ker) x) (h : S.a γ x = x) (v : g ∈ N) (l : ‖S.z g‖ ≤ ‖S.z γ‖) :
    S.a g x = x := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  obtain ⟨y, a, d⟩ := T.cont_diff_at_smul_fderiv_apply.1.exists_dist_lt x e
  obtain ⟨N₁, n₁, q⟩ := (T.cont_diff_at_smul_fderiv_apply.2 y a).2
  obtain ⟨N₂, n₂, le⟩ : ∃ N₂ ∈ S.𝒪, N₂ ≤ N₁ ⊓ N := n.elim ((T.exists_spanning_field_generators N₁ n₁).2.2.1 N) fun n => ⟨N₁, n₁, by simp [n]⟩
  obtain ⟨δ, d0, s⟩ := (T.exists_spanning_field_generators N₂ n₂).2.2.2
  obtain ⟨k, hk⟩ := exi_145 _ (exi_103 S g) map_zeta_ratio_inv_action (oscillation_bound_ne_zero z0) l δ d0
  obtain ⟨g', m, e'⟩ := s (S.χ (g * (γ ^ k)⁻¹)) (by
    rw [← mul_one ‖_‖, ← PadicInt.norm_units (S.χ (γ ^ k)), ← norm_mul, sub_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right,
      one_mul, norm_sub_rev]
    exact (congrArg (‖· - _‖) (oscillation_map_pow k)).trans_le hk)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, S.a (γ ^ k) x = x := fun k => by
    induction k with
    | zero => rw [pow_zero, determinant_equations_of_local_bounds]
    | succ k ih => rw [pow_succ, valuation_matrix_aeval, h, ih]
  rw [show g = g' * (g'⁻¹ * (g * (γ ^ k)⁻¹) * γ ^ k) by group, valuation_matrix_aeval, valuation_matrix_aeval, exists_uniform_valuation_bound_of_is_algebraic, f _ (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem
    (Subgroup.mem_inf.1 (le m)).2) (mul_mem v (inv_mem (pow_mem u k))), by
      rw [MonoidHom.mem_ker, map_mul, ← e', map_inv, inv_mul_cancel]⟩), zero_add,
    show S.a g' x - x = S.a g' (x - y) - (x - y) by rw [map_sub, q _ (le m).1]; ring]
  rw [dist_eq_norm] at d
  exact norm_sub_le_of_ultrametric ((T.iso _ _).trans_le d.le) d.le))
theorem exists_approx_of_decomposition_invariant (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : x ∈ polar_bilinear_form ζ A r) :
    ∃ x₀ ∈ polar_bilinear_form ζ A r, ∃ y ∈ polar_bilinear_form ζ A (p * r), S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, map_zero _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    obtain ⟨_, evr_100, y', blm_100, def_100, rfl⟩ := b
    exact ⟨_, add_mem a1 evr_100, _, add_mem a2 blm_100, by rw [map_add, a3, def_100], by rw [map_add]; ring⟩
  | neg _ _ a =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    exact ⟨_, neg_mem a1, _, neg_mem a2, by rw [map_neg, a3], by rw [map_neg]; ring⟩
  | mem _ h =>
  obtain ⟨c, a, j, i, f, n, rfl⟩ := h
  have m : ∀ j i, c * ζ j ^ i ∈ polar_bilinear_form ζ A r := fun j i => AddSubgroup.subset_closure ⟨c, a, j, i, f, n, rfl⟩
  have hp : p.Prime := Fact.out
  induction j generalizing i with
  | zero => exact ⟨_, m 0 i, 0, zero_mem _, by rw [T.definable_coordinate_bounds.1, one_pow, mul_one, f _ trivial], by simp⟩
  | succ j ih =>
  by_cases d : p ∣ i
  · obtain ⟨i, rfl⟩ := d
    rw [pow_mul, (T.definable_coordinate_bounds.2.2 j).1]
    exact ih i
  by_cases l : ‖S.z γ‖ < (p : ℝ) ^ (-j : ℤ)
  · refine ⟨_, m (j + 1) i, 0, zero_mem _, ?_, by simp⟩
    rw [map_mul, map_pow, f _ trivial, arithmeticAction_1 T (n := 1) (j := j + 1) ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 (by simpa [eval_eq_theta_product_ratio] using l)), pow_one]
  obtain ⟨k, hk⟩ := exi_145 (exi_103 S γ) (1 + p ^ j : ℕ) map_zeta_ratio_inv_action (oscillation_bound_ne_zero z0) (by simpa [eval_eq_theta_product_ratio] using l) _ (zpow_pos (ad_sq_sub_two_i_smul_ad_eq_zero (p := p)) (-(j + 1 : ℕ) : ℤ))
  have e1 : ζ (j + 1) ^ p ^ j = ζ 1 := add_comm 1 j ▸ residue_factors_through_zmod T j 1
  have e0 : ζ 1 ^ p = 1 := (T.definable_coordinate_bounds.2.2 0).1.trans T.definable_coordinate_bounds.1
  have eventually_eq_of_equal_invariants : j ≠ 0 := fun e => l (by simpa [e] using map_zeta_ratio_inv_action)
  have b := arithmeticAction_1 T (oscillation_map_pow (γ := γ) k ▸ hk)
  rw [pow_add, pow_one, e1] at b
  have b' : S.a (γ ^ k) (ζ 1) = ζ 1 := by
    rw [← e1, map_pow, b, mul_pow, ← Nat.succ_pred_eq_of_ne_zero eventually_eq_of_equal_invariants, pow_succ' p, pow_mul (ζ 1), e0, one_pow, mul_one]
  have id : ∀ (η : S.Λ) (q : ℕ), (η - 1) * ∑ s ∈ range q, s • η ^ s = q • η ^ q - η * ∑ s ∈ range q, η ^ s := fun η q => by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; simp only [nsmul_eq_mul]; push_cast; ring
  have pc : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have s0 : ∑ s ∈ range p, (ζ 1 ^ i) ^ s = 0 := by
    obtain ⟨i', -, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.coprime_iff_not_dvd.2 d).symm hp.one_lt
    obtain ⟨t, ht⟩ := sub_one_dvd_pow_sub_one (ζ 1 ^ i) i'
    have q := id (ζ 1) p
    rw [← pow_mul, pow_eq_pow_mod _ e0, e, pow_one] at ht
    rw [T.definable_coordinate_bounds.2.1, e0, mul_zero, sub_zero] at q
    refine (smul_eq_zero.1 (?_ : (p : ℚ_[p]) • (_ : S.Λ) = 0)).resolve_left pc
    rw [Nat.cast_smul_eq_nsmul, ← mul_one (∑ s ∈ range p, _), ← mul_smul_comm, ← q]
    conv_lhs => congr; rfl; congr; rw [ht]
    rw [mul_assoc, ← mul_assoc, geom_sum_mul, pow_right_comm, e0, one_pow, sub_self, zero_mul]
  have frame_residual : (p : ℚ_[p])⁻¹ • ∑ s ∈ range p, s • (c * ζ (j + 1) ^ i * (ζ 1 ^ i) ^ s) ∈ polar_bilinear_form ζ A (p * r) :=
    smul_mem_polar_bilinear_form _ (by rw [norm_inv, Padic.norm_p, inv_inv]) (sum_mem fun s _ => nsmul_mem (by
      rw [← e1, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; exact m _ _) _)
  refine ⟨0, zero_mem _, _, sum_mem (t := range k) fun s _ => (exists_bounded_orbit T (mul_nonneg ad_sq_sub_two_i_smul_ad_eq_zero.le tendsto_inv_pow_at_top_zero) frame_residual).2.2 (γ ^ s), map_zero _, ?_⟩
  rw [zero_add, map_sum, ← sum_sub_distrib]
  simp only [← valuation_matrix_aeval, ← pow_succ']
  rw [sum_range_sub (fun s => S.a (γ ^ s) _), pow_zero, determinant_equations_of_local_bounds, map_smul, ← smul_sub, eq_inv_smul_iff₀ pc]
  simp only [map_sum, map_nsmul, map_mul, map_pow (S.a (γ ^ k)), b, b', f _ trivial, ← mul_smul_comm, ← mul_sum]
  have q := id (ζ 1 ^ i) p
  rw [s0, pow_right_comm, e0, one_pow, mul_zero, sub_zero] at q
  rw [Nat.cast_smul_eq_nsmul, mul_pow, nsmul_eq_mul]
  rw [nsmul_eq_mul] at q
  linear_combination -(c * ζ (j + 1) ^ i) * q
theorem mab_100 (a : x ∈ A) (f : S.ThetaLevelHypotheses S.χ.ker x) (n : ‖S.a γ x - x‖ ≤ r) : ∃ y ∈ polar_bilinear_form ζ A (p * (p ^ 2 * r)), S.a γ (x - y) = x - y := by
  have tendsto_inv_pow_at_top_zero := mul_nonneg (sq_nonneg (p : ℝ)) ((norm_nonneg _).trans n)
  have s := exists_bounded_orbit T (by positivity) (mem_polar_of_level_bound T a f le_rfl)
  obtain ⟨v, -, y, b, c, d⟩ := exists_approx_of_decomposition_invariant T exi_145 map_zeta_ratio_inv_action z0 tendsto_inv_pow_at_top_zero (mem_polar_of_level_bound T (sub_mem ((T.cont_diff_at_smul_fderiv_apply.2 x a).1 γ) a)
    (WeightedIrreducibilityBounds.projection_sum_smul_eq_self (sub_mem (exists_bounded_orbit T (by positivity) (s.2.2 γ)).1 s.1)) n)
  have e : S.a γ (x - y) - (x - y) = v := by rw [map_sub]; linear_combination d
  exact ⟨y, b, sub_eq_zero.1 (exists_bounded_local_ideal_expansion T (sub_mem s.1 (exists_bounded_orbit T (mul_nonneg ad_sq_sub_two_i_smul_ad_eq_zero.le tendsto_inv_pow_at_top_zero) b).1) (by rw [e, c]))⟩
theorem exists_auxiliary_scale (f : S.ThetaLevelHypotheses S.χ.ker x) (h : S.a γ (S.a γ x - x) = S.a γ x - x) : S.a γ x = x :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  have q : (1 : ℝ) ≤ p * p ^ 2 := one_le_mul_of_one_le_of_one_le analytic_composition_bound.le (one_le_pow₀ analytic_composition_bound.le)
  obtain ⟨x', a, f', d⟩ := exists_linear_map_of_period_uniformization T f (div_pos e (one_pos.trans_le q))
  have s := exists_bounded_orbit T (by positivity) (mem_polar_of_level_bound T a f' le_rfl)
  have d1 := norm_sub_le_of_ultrametric ((T.iso γ _).trans_le d) d
  obtain ⟨y, b, c⟩ := mab_100 T exi_145 map_zeta_ratio_inv_action z0 (sub_mem ((T.cont_diff_at_smul_fderiv_apply.2 x' a).1 γ) a) (WeightedIrreducibilityBounds.projection_sum_smul_eq_self (sub_mem (exists_bounded_orbit T (by positivity) (s.2.2 γ)).1 s.1))
    (le_of_eq_of_le (congrArg norm (by simp only [map_sub] at h ⊢; linear_combination h)) (norm_sub_le_of_ultrametric d1 ((T.iso γ _).trans_le d1)))
  rw [← mul_assoc, mul_div_cancel₀ _ (one_pos.trans_le q).ne'] at b
  obtain ⟨y₀, exi_122, y', evr_100, c0, c1⟩ := exists_approx_of_decomposition_invariant T exi_145 map_zeta_ratio_inv_action z0 e.le b
  have k : S.a γ (x' - y') - (x' - y') = S.a γ x' - x' - y + y₀ := by rw [map_sub]; linear_combination c1
  have := exists_bounded_local_ideal_expansion T (γ := γ) (sub_mem s.1 (exists_bounded_orbit T (mul_nonneg ad_sq_sub_two_i_smul_ad_eq_zero.le e.le) evr_100).1) (by rw [k, map_add, c, c0])
  rw [zero_add, show S.a γ x - x = S.a γ (x - x') - (x - x') - (y₀ - y) by rw [map_sub]; linear_combination this - k]
  exact norm_sub_le_of_ultrametric (d1.trans (div_le_self e.le q)) (norm_sub_le_of_ultrametric (exists_bounded_orbit T e.le exi_122).2.1 (exists_bounded_orbit T e.le b).2.1)))
theorem prime_power_modulus_comparison [CompleteSpace S.Λ] (f : S.ThetaLevelHypotheses S.χ.ker x) : ∃ x₀ y, S.ThetaLevelHypotheses S.χ.ker y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧
    ‖x₀‖ ≤ p ^ 3 * ‖x‖ ∧ ‖y‖ ≤ p ^ 3 * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | z
  · exact ⟨0, 0, f, map_zero _, by simp, by simp, by simp⟩
  have o : ∀ n : ℕ, 0 < ‖x‖ * 2⁻¹ ^ n := fun n => mul_pos (norm_pos_iff.2 z) (by positivity)
  have : ∀ n : ℕ, ∃ y ∈ A, S.ThetaLevelHypotheses S.χ.ker y ∧ ‖x - y‖ ≤ ‖x‖ * 2⁻¹ ^ n ∧ (n = 0 → y = 0) := fun n => n.casesOn
    ⟨0, zero_mem _, fun _ _ => map_zero _, by simp, fun _ => rfl⟩ fun n => (exists_linear_map_of_period_uniformization T f (o _)).imp fun _ h => ⟨h.1, h.2.1, h.2.2, nofun⟩
  choose u a f' d u0 using this
  choose v _ y b c e using fun n => exists_approx_of_decomposition_invariant T exi_145 map_zeta_ratio_inv_action z0 (mul_nonneg (sq_nonneg _) (o n).le) (mem_polar_of_level_bound T (sub_mem (a (n + 1)) (a n))
    (fun g w => by rw [map_sub, f' _ g w, f' _ g w]) (le_of_eq_of_le (congrArg norm (by ring)) (norm_sub_le_of_ultrametric (d n) ((d (n + 1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) (norm_nonneg _))))))
  have b' := fun n => exists_bounded_orbit T (mul_nonneg ad_sq_sub_two_i_smul_ad_eq_zero.le (mul_nonneg (sq_nonneg _) (o n).le)) (b n)
  have n1 : ∀ n, ‖y n‖ ≤ p ^ 3 * ‖x‖ * 2⁻¹ ^ n := fun n => (b' n).2.1.trans_eq (by ring)
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => ∑ i ∈ range n, y i) 2⁻¹ _ (by norm_num)
    fun n => by rw [dist_comm, dist_eq_norm, sum_range_succ, add_sub_cancel_left]; exact n1 n)
  have power_growth_estimate_of_le_pow : ‖Y‖ ≤ p ^ 3 * ‖x‖ := le_of_tendsto' hY.norm fun n => nonarchimedean_sum_le_of_forall_le (by positivity) fun i =>
    (n1 i).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have local_condition_of_not_dvd : Tendsto u atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sub_rev _ _).trans_le (d n)) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul ‖x‖))
  have t0 : Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 (x - (S.a γ Y - Y))) :=
    (local_condition_of_not_dvd.sub ((((matrix_reduction_of_auxiliary_bounds T γ).tendsto Y).comp hY).sub hY)).congr fun n => by
      rw [Function.comp_apply, map_sum, ← sub_zero (u n), ← u0 0 rfl, ← sum_range_sub u, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [e i]; ring
  exact ⟨_, Y, fun g w => tendsto_nhds_unique ((((matrix_reduction_of_auxiliary_bounds T g).tendsto Y).comp hY).congr fun n =>
      WeightedIrreducibilityBounds.projection_sum_smul_eq_self (sum_mem fun i _ => (b' i).1) g w) hY,
    tendsto_nhds_unique ((((matrix_reduction_of_auxiliary_bounds T γ).tendsto _).comp t0).congr fun n => (map_sum _ _ _).trans (sum_congr rfl fun i _ => c i)) t0,
    by ring, norm_sub_le_of_ultrametric (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ analytic_composition_bound.le)) (norm_sub_le_of_ultrametric ((T.iso _ _).trans_le power_growth_estimate_of_le_pow) power_growth_estimate_of_le_pow), power_growth_estimate_of_le_pow⟩

end finite_scale_index.PadicIntertwinerCompatibility.descends_to_subfield
