module

public import P.RecursiveWeightBoundZero_M39982
import P.ContDiffClmApplyOfContDiff_M01067

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

private def weighted_polynomial_equiv (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem weighted_polynomial_equiv_X_pow (l : ℕ) : weighted_polynomial_equiv p m (Polynomial.X ^ l) = lie_preservation_equations l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem weighted_equiv_variable_mul (f : (ZMod (p ^ (m + 1)))[X]) :
    weighted_polynomial_equiv p m (Polynomial.X * f) = exists_polynomial_lift_with_support p m (· + 1) (weighted_polynomial_equiv p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, weighted_polynomial_equiv_X_pow, reindex_basis_vector]

private def eval_eq_zero_of_mapped_theta_vanishing (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem var_sub_one_mem_annihilator : Polynomial.X - 1 ∈ eval_eq_zero_of_mapped_theta_vanishing p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem projection_mem_bound : (p : (ZMod (p ^ (m + 1)))[X]) ∈ eval_eq_zero_of_mapped_theta_vanishing p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem prime_power_sub_one_mem_ideal_pow : Polynomial.X ^ p ^ m - 1 ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one projection_mem_bound (SModEq.sub_mem.2 var_sub_one_mem_annihilator) m)

omit [Fact p.Prime] in
private theorem eval_one_eq_zero_of_mem_pow {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (eval_eq_zero_of_mapped_theta_vanishing p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [eval_eq_zero_of_mapped_theta_vanishing, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem weighted_equiv_ideal_power_membership (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ n) :
    ∃ G : WeightedIrreducibilityBounds p m, X.SubmoduleExpr Nat.cast G ∧ weighted_polynomial_equiv p m f ∈ G ∧ ∀ v ∈ G, (weighted_polynomial_equiv p m).symm v ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .weighted_bounds_submodule_expr (weighted_polynomial_equiv p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (exists_polynomial_lift_with_support p m (· + 1) - LinearMap.id : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[_] _) (weighted_polynomial_equiv p m g) =
        weighted_polynomial_equiv p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, weighted_equiv_variable_mul]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (weighted_polynomial_equiv p m g) =
        weighted_polynomial_equiv p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (eval_eq_zero_of_mapped_theta_vanishing p m)] at hf
    conv at hf => enter [1, 1]; rw [eval_eq_zero_of_mapped_theta_vanishing, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, h_arg_9675, eventual_transform_set⟩ := ih hy
    obtain ⟨G', hG', h_loc_383, h_arg_5977⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (weighted_polynomial_equiv p m).symm v ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ n := fun v wed_100 => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 wed_100
      exact map_add (weighted_polynomial_equiv p m).symm u u' ▸ add_mem (eventual_transform_set u hu) (h_arg_5977 u' hu')
    refine ⟨_, (hG.ana_100 hG').con_101, ?_, fun v wed_100 => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left h_arg_9675, rfl⟩ ⟨_, Submodule.mem_sup_right h_loc_383, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 wed_100
      rw [← (weighted_polynomial_equiv p m).apply_symm_apply u, ← (weighted_polynomial_equiv p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (eval_eq_zero_of_mapped_theta_vanishing p m)]
      exact add_mem (Ideal.mul_mem_mul var_sub_one_mem_annihilator (sub u hu)) (Ideal.mul_mem_mul projection_mem_bound (sub u' hu'))

private theorem cast_chart_difference : X.SubmoduleExpr Nat.cast (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (p ^ m) - lie_preservation_equations 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (weighted_polynomial_equiv p m).symm (lie_preservation_equations 0) = 1 := by rw [← weighted_polynomial_equiv_X_pow, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (weighted_polynomial_equiv p m).symm (lie_preservation_equations (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← weighted_polynomial_equiv_X_pow, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := weighted_equiv_ideal_power_membership X (m + 1) prime_power_sub_one_mem_ideal_pow
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.mat_100 {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (lie_equations_mem_weighted_bounds (by simp)) (lie_equations_mem_weighted_bounds (by simp))⟩) fun v wed_100 => ?_
  obtain ⟨wed_100, hs⟩ := wed_100
  rw [weighted_bounds_of_set, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := eval_one_eq_zero_of_mem_pow (sub _ wed_100)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem EquivariantPrimeFamily.single_support_of_eval_eq_one {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v a = 1) : X.weighted_support_condition (Finsupp.single a 1) (map_aeval_eq_zero_of_ker_le v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.weighted_support_condition (Finsupp.single (p ^ m) 1) (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (p ^ m) - lie_preservation_equations 0)) := by
    refine .saturated_cancel_polynomial_smul m ((cast_chart_difference X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact lie_equations_mem_weighted_bounds (by simp)
    · exact lie_equations_mem_weighted_bounds (by simp [hq.symm])
  let f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
    (Finsupp.lapply (p ^ m)).smulRight (lie_preservation_equations a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have h_loc_11532 : ∀ u, f u = u (p ^ m) • lie_preservation_equations a - u 0 • v.erase a := fun _ => rfl
  have hf : MonodromySubspaceConditions f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [h_loc_11532]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using lie_equations_mem_weighted_bounds (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine mem_supported_iff.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra eva_108
        exact hl' (by simp [hl, eva_108])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (lie_preservation_equations (p ^ m) - lie_preservation_equations 0) = v := by
    rw [h_loc_11532]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((SubmoduleExpr.submodule_expr_of_weighted_support (Submodule.fg_span_singleton _) h₁).map hf).weighted_support_of_submodule_expr
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end Ari_102.Pri_101
