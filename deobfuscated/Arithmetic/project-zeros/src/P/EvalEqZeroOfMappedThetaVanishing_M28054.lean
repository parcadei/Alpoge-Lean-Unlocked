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

private def weighted_polynomial_equiv (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem weighted_polynomial_equiv_X_pow (l : ℕ) : weighted_polynomial_equiv p m (Polynomial.X ^ l) = lie_preservation_equations l := by
  simpa [weighted_polynomial_equiv, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem weighted_equiv_variable_mul (f : (ZMod (p ^ (m + 1)))[X]) :
    weighted_polynomial_equiv p m (Polynomial.X * f) = exists_polynomial_lift_with_support p m (· + 1) (weighted_polynomial_equiv p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, weighted_polynomial_equiv_X_pow, weighted_polynomial_equiv_X_pow, map_smul, reindex_basis_vector]

private def eval_eq_zero_of_mapped_theta_vanishing (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem var_sub_one_mem_annihilator : Polynomial.X - 1 ∈ eval_eq_zero_of_mapped_theta_vanishing p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem projection_mem_bound : (p : (ZMod (p ^ (m + 1)))[X]) ∈ eval_eq_zero_of_mapped_theta_vanishing p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem prime_power_sub_one_mem_ideal_pow : Polynomial.X ^ p ^ m - 1 ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 var_sub_one_mem_annihilator).pow_pow_add_one projection_mem_bound m)

omit [Fact p.Prime] in
private theorem eval_one_eq_zero_of_mem_pow {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (eval_eq_zero_of_mapped_theta_vanishing p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [eval_eq_zero_of_mapped_theta_vanishing, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem weighted_equiv_ideal_power_membership (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ n) :
    ∃ G : WeightedIrreducibilityBounds p m, X.SubmoduleExpr Nat.cast G ∧ weighted_polynomial_equiv p m f ∈ G ∧
      ∀ v ∈ G, (weighted_polynomial_equiv p m).symm v ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨weighted_bounds_of_set p m (weighted_polynomial_equiv p m f).support, EquivariantPrimeFamily.SubmoduleExpr.weighted_bounds_submodule_expr _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (eval_eq_zero_of_mapped_theta_vanishing p m) n] at hf
    nth_rw 1 [eval_eq_zero_of_mapped_theta_vanishing] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, h_loc_24887, h_loc_10308⟩ := ih hy
    obtain ⟨G', hG', h_loc_9730, h_arg_7947⟩ := ih hz
    have h_le_5658 : ∀ u ∈ G ⊔ G', (weighted_polynomial_equiv p m).symm u ∈ eval_eq_zero_of_mapped_theta_vanishing p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (h_loc_10308 g hg) (h_arg_7947 g' hg')
    have e₁ : ∀ s, weighted_polynomial_equiv p m ((Polynomial.X - 1) * s) =
        (exists_polynomial_lift_with_support p m (· + 1) - LinearMap.id : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[_] _) (weighted_polynomial_equiv p m s) := by
      simp [sub_mul, weighted_equiv_variable_mul]
    have e₂ : ∀ s, weighted_polynomial_equiv p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] _)
          (weighted_polynomial_equiv p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.ana_100 hG').con_101, ?_, fun v wed_100 => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left h_loc_24887))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right h_loc_9730))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 wed_100
      rw [pow_succ' (eval_eq_zero_of_mapped_theta_vanishing p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (weighted_polynomial_equiv p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul var_sub_one_mem_annihilator (h_le_5658 u hu)
      · rw [← (weighted_polynomial_equiv p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul projection_mem_bound (h_le_5658 u' hu')

private theorem cast_chart_difference : X.SubmoduleExpr Nat.cast (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (p ^ m) - lie_preservation_equations 0)) := by
  obtain ⟨G, hG, hf, wed_100⟩ := weighted_equiv_ideal_power_membership X (m + 1) prime_power_sub_one_mem_ideal_pow
  have auxiliary_polynomial_substitution_1 : ∀ l, (weighted_polynomial_equiv p m).symm (lie_preservation_equations l) = Polynomial.X ^ l := fun l =>
    (weighted_polynomial_equiv p m).symm_apply_eq.2 (weighted_polynomial_equiv_X_pow l).symm
  convert hG.mat_100 {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨h_loc_2787, h_mem_1658⟩ => ?_
  · rwa [map_sub, weighted_polynomial_equiv_X_pow, ← pow_zero Polynomial.X, weighted_polynomial_equiv_X_pow] at hf
  · exact sub_mem (lie_equations_mem_weighted_bounds (by simp)) (lie_equations_mem_weighted_bounds (by simp))
  rw [SetLike.mem_coe, weighted_bounds_of_set, Finsupp.supported_eq_span_single, Set.image_pair] at h_mem_1658
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h_mem_1658
  have h0 := eval_one_eq_zero_of_mem_pow (wed_100 _ h_loc_2787)
  simp only [map_add, map_smul, auxiliary_polynomial_substitution_1, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem EquivariantPrimeFamily.single_support_of_eval_eq_one {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v a = 1) : X.weighted_support_condition (Finsupp.single a 1) (map_aeval_eq_zero_of_ker_le v) := by
  refine EquivariantPrimeFamily.weighted_support_condition.saturated_cancel_polynomial_smul m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
    (Finsupp.lapply (p ^ m)).smulRight (lie_preservation_equations a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : MonodromySubspaceConditions f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => mem_supported_iff.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (map_aeval_eq_zero_of_ker_le (lie_preservation_equations (p ^ m) - lie_preservation_equations 0)).map f = map_aeval_eq_zero_of_ker_le v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((cast_chart_difference X).map hf).weighted_support_of_submodule_expr

end Ari_102.Pri_101
