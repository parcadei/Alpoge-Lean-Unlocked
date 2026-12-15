module
public import P.PolynomialConditionOfLocalEstimates_M58536
public import P.WeightSingle_M81211

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem witt_coordinate_ideal_congr {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (Pol_101 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    witt_coordinate_ideal p K dep n f t = witt_coordinate_ideal p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold witt_coordinate_ideal
  rw [he]

private theorem witt_coordinate_ideal_antitone {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (Pol_101 K dep)) {t t' : ℝ} (h : t ≤ t') : witt_coordinate_ideal p K dep n f t' ≤ witt_coordinate_ideal p K dep n f t := by
  unfold witt_coordinate_ideal
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)))

theorem norm_bounds_rename_cast_succ {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    padic_pair_to_triple p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f) =
      disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename Fin.castSucc f) := by
  have he : (padic_pair_to_triple p n).comp (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) =
      (disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, disjoint_average_norm_dist_bounds, aeval_X, rename_X, exists_universal_support_polynomial, WittVector.coeff_mk, constant_pair, dif_pos hn, map_pow, padic_pair_to_triple]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, WittVector.coeff_mk, constant_pair, hn]
  exact DFunLike.congr_fun he f

theorem pair_to_triple_mem_weight_filtration {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}
    (h : P ∈ weight_filtration_1 p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun i => ω (Fin.castSucc i)) γ) :
    padic_pair_to_triple p n P ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω γ := by
  exact MultivariatePolynomials_1.rename_mem_weight_filtration (φ := Fin.castSucc) (fun _ => rfl) h

theorem variable_image_mem_weighted_subspace {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : disjoint_average_norm_dist_bounds p dep K (X l) ∈ weighted_polynomial_subspace p dep K ω (ω l) := by
  have wed_100 : 0 < dep l := hl
  have hb : disjoint_average_norm_dist_bounds p dep K (X l) = X (⟨(l, 0), wed_100⟩ : RelationTerm dep) ^ p ^ (dep l - 1) := by
    rw [disjoint_average_norm_dist_bounds, aeval_X]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos wed_100]
    rfl
  have hX := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := K) (ω := ω) (⟨(l, 0), wed_100⟩ : RelationTerm dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem mem_weight_filtration_of_degree_le {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : disjoint_average_norm_dist_bounds p dep K f ∈ weight_filtration_1 p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact mem_iff_support_weight_le.2 fun a ha =>
    (mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem witt_associated_submodule_mono {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
  unfold associated_submodule_2
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem mul_mem_mul_weight_filtration {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (Pol_101 K dep)} {a b : ℝ} {N c : Pol_101 K dep} (hN : N ∈ M * weight_filtration_1 p dep K 1 a) (hc : c ∈ weight_filtration_1 p dep K 1 b) :
    N * c ∈ M * weight_filtration_1 p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * weight_filtration_1 p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (mul_mem_weight_filtration_add_2 hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end w_arith.Roth_1
