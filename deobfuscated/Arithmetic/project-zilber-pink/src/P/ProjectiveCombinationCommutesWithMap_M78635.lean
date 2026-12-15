module
public import P.ExistsLocalReconstructionChart_M01257
public import P.PairedWeightedOrderEstimates_M58930

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem projective_combination_commutes_with_map (l : OnePoint k) (x y : k[X]) :
    projective_polynomial_combination (l.map φ) (x.map φ) (y.map φ) = (projective_polynomial_combination l x y).map φ := by
  cases l <;> simp [projective_polynomial_combination, Polynomial.map_sub]
theorem finite_place_order_map_eq (b : OnePoint k) (D : ℕ) (q : k[X]) :
    finite_place_order (b.map φ) D (q.map φ) = finite_place_order b D q := by
  cases b <;> simp [finite_place_order, ← eq_rootMultiplicity_map φ.injective]
theorem analytic_evaluation_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : is_analytic_evaluation n N b l D x y) :
    is_analytic_evaluation n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun v wed_100 => ?_⟩
  rw [projective_combination_commutes_with_map, finite_place_order_map_eq, Polynomial.map_eq_zero]
  exact h.2.2 v wed_100
theorem weighted_root_polynomial_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    weighted_root_polynomial n N (fun v => (b v).map φ) = (weighted_root_polynomial n N b).map φ := by
  rw [weighted_root_polynomial, weighted_root_polynomial, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun v _ => by cases b v <;> simp
theorem weighted_order_difference_map_le {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : local_reconstruction_condition (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    weighted_order_difference (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      weighted_order_sum (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    exists_analytic_evaluation_pair n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f₀, g₀, h₀, h₀'⟩ := exists_local_reconstruction_chart (fun v => 2 * n v) (fun v => even_two_mul _) N
  have hle := h.2 f₀ g₀ h₀.1
  have hk := analytic_evaluation_comparison (Set.injOn_id _) hG hs hs' hd h.1
  have e1 : f * y = g * x → weighted_order_sum (fun v => 2 * n v) N f g = 2 * G := hk.1
  have e2 : f * y ≠ g * x → weighted_order_sum (fun v => 2 * n v) N f g ≤ -(2 * G) := hk.2
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = weighted_root_polynomial n N (fun v => (id v).map φ) := by
    rw [weighted_root_polynomial_map, ← hd, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  have hk' := analytic_evaluation_comparison hinj hG (analytic_evaluation_map φ hs) (analytic_evaluation_map φ hs') hd' h'
  have spe_100 : f' * y.map φ = g' * x.map φ →
      weighted_order_difference (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' = 2 * G := hk'.1
  have finite_prime_condition_of_max_valuation_diff : f' * y.map φ ≠ g' * x.map φ →
      weighted_order_difference (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ -(2 * G) := hk'.2
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := e1 e | have := e2 e
  all_goals first | have := spe_100 e' | have := finite_prime_condition_of_max_valuation_diff e'
  all_goals omega
theorem weighted_order_difference_reindex_fin (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    weighted_order_difference (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = weighted_order_difference a N b l f g := by
  rw [weighted_order_difference, weighted_order_difference, Equiv.sum_comp N.equivFin.symm fun v : N => submodule_le_of_prime_scale (a v) (b v) (l v) f g,
    Finset.sum_coe_sort N fun v => submodule_le_of_prime_scale (a v) (b v) (l v) f g]
variable [DecidableEq k']
theorem exists_affine_lift_after_projective_action [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have : Finite k' := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite, hc a]
    linear_combination c * mul_inv_cancel₀ (hc a)
theorem exists_coprime_polynomial_pair {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : local_reconstruction_condition (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      weighted_order_difference (fun v => 2 * n v) N b (fun v => v.map φ) F G = weighted_order_sum (fun v => 2 * n v) N f g ∧
      (∀ s, rational_map_apply F G (b s) = (rational_map_apply f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        weighted_order_difference (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          weighted_order_sum (fun v => 2 * n v) N f g := by
  obtain ⟨is_unit_of_matrix_base_change, com_102⟩ := weighted_order_and_evaluation_map φ (fun v => 2 * n v) N id id f g
  have hc : IsCoprime (f.map φ) (g.map φ) := by simpa using h.1.map (mapRingHom φ)
  obtain ⟨hcop, weight_difference_bound, hlv⟩ :=
    paired_weighted_order_estimates γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) hc
  refine ⟨_, _, hcop, ?_, fun s => by rw [hlv, hb]; exact com_102 s, fun F' G' hFG => ?_⟩
  · rw [weight_difference_bound, show (fun v => γ • b v) = fun v : OnePoint k => v.map φ from funext hb]
    exact is_unit_of_matrix_base_change
  obtain ⟨h_loc_15885, h_loc_10854, -⟩ := paired_weighted_order_estimates γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at h_loc_10854
  rw [← h_loc_10854]
  exact weighted_order_difference_map_le φ h h_loc_15885

end Ari_102.PrimeLocalAnalysis.dedekind_number_ring_condition
