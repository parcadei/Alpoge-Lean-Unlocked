import P.HomogeneousTripleComparison_M17705

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem value_direct_sum_ge_log_card {κ : Type} [Fintype κ] {x : ℂ → κ → ℂ} {y : κ → ℂ} (h : ∀ k, HasDerivAt (x · k) (y k) 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (x t) P) (∑ k, eval (x 0) (pderiv k P) * y k) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    convert hp.fun_mul (h i) using 1
    · simp
    · simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite, Finset.sum_mul, add_comm, mul_comm,
        mul_left_comm, Finset.mul_sum, mul_add]
theorem span_image_injective_comp {V W W' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {f : V → W} (hf : IsLinearMap ℂ f) (ψ : W →ₗ[ℂ] W') (hψ : Function.Injective ψ) (H : ι → V) :
    (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))).map ψ = Submodule.span ℂ (Set.range fun k => ψ (f (H k))) ∧
      Module.finrank ℂ (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))) = (Set.range fun k => ψ (f (H k))).finrank ℂ := by
  refine (and_iff_left_of_imp fun e => ?_).2 ?_
  · rw [Set.finrank, ← e]
    exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq
  · rw [show f = hf.mk' f from rfl, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
def exists_limit_polynomial_system {n : ℕ} {K : Type} (d : K × power_series_order_ideal n × power_series_order_ideal n → ℂ) : Submodule ℂ (upper_half_plane_relation n ℂ) :=
  Submodule.span ℂ (Set.range fun k => Matrix.of fun i j => d (k, i, j))
theorem valuation_estimate_of_local_coordinates (k : AdmissibleMatrixHypotheses) (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type) (_ : Fintype L)
    (R : L → MvPolynomial ((K × power_series_order_ideal n × power_series_order_ideal n) ⊕ double_block_equiv n) ℂ), ∀ d T,
    ((∀ l, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) (R l) = 0) ↔ finite_evaluation_comparison (exists_limit_polynomial_system d) T ≤ μ ∧ matrix_comparison_of_valuative_condition (exists_limit_polynomial_system d) T ≤ μ') ∧ (finite_evaluation_comparison (exists_limit_polynomial_system d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (zpow_mul_mem_padic_int_iff (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ exists_limit_polynomial_system d, derivation_to_triples T * Y * stacked_period_matrix T = 0 →
        (derivation_to_triples Δ - derivation_to_triples 0) * Y * stacked_period_matrix T + derivation_to_triples T * Y * (stacked_period_matrix Δ - stacked_period_matrix 0) ∈
          Submodule.span ℂ ((fun A : upper_half_plane_relation n ℂ => derivation_to_triples T * A * stacked_period_matrix T) '' exists_limit_polynomial_system d)) := by
  obtain ⟨n₀, P₀, h₀⟩ := k.admissible_polynomial_relation K (double_block_equiv n) μ
  obtain ⟨n₁, P₁, h₁⟩ := k.admissible_polynomial_relation K (Fin n × power_series_order_ideal n ⊕ power_series_order_ideal n × Fin n) μ'
  obtain ⟨L', R', H', e⟩ : ∃ (L' : Matrix (Fin n) (power_series_order_ideal n) _) (R' : Matrix (power_series_order_ideal n) (Fin n) _) (H' : K → upper_half_plane_relation n _), ∀ d T,
      L'.map (eval (Sum.elim d (zpow_mul_mem_padic_int_iff T))) = derivation_to_triples T ∧ R'.map (eval (Sum.elim d (zpow_mul_mem_padic_int_iff T))) = stacked_period_matrix T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (zpow_mul_mem_padic_int_iff T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), fun d T => ⟨by
        ext i (j | j) <;> simp [derivation_to_triples, zpow_mul_mem_padic_int_iff, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [stacked_period_matrix, zpow_mul_mem_padic_int_iff, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let h_loc_16503 : WittCoordinateLift n →ₗ[ℂ] double_block_equiv n → ℂ := ⟨⟨zpow_mul_mem_padic_int_iff, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (power_series_order_ideal n) ℂ × Matrix (power_series_order_ideal n) (Fin n) ℂ →ₗ[ℂ] Fin n × power_series_order_ideal n ⊕ power_series_order_ideal n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective h_loc_16503 := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => h_loc_16503 (derivation_to_triples T * (Matrix.of fun i j => d (p.1, i, j)) * stacked_period_matrix T) p.2) (P₀ l) := fun d T l => by
    rw [eval_bind_2]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, inferInstance, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := span_image_injective_comp (f := fun A : upper_half_plane_relation n ℂ => derivation_to_triples T * A * stacked_period_matrix T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ h_loc_16503 i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, add_le_mul_add_div⟩ := span_image_injective_comp (f := fun A : upper_half_plane_relation n ℂ => (derivation_to_triples T * A, A * stacked_period_matrix T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [finite_evaluation_comparison, matrix_comparison_of_valuative_condition, exists_limit_polynomial_system, r2, add_le_mul_add_div, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, eval_bind_2]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have def_101 : ∀ t : ℂ, derivation_to_triples (T + t • Δ) = derivation_to_triples T + t • (derivation_to_triples Δ - derivation_to_triples 0) := fun t => by ext i (j | j) <;> simp [derivation_to_triples, add_comm]
  have ist_100 : ∀ t : ℂ, stacked_period_matrix (T + t • Δ) = stacked_period_matrix T + t • (stacked_period_matrix Δ - stacked_period_matrix 0) := fun t => by ext (i | i) j <;> simp [stacked_period_matrix]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, def_101, ist_100] at h'
  generalize derivation_to_triples Δ - derivation_to_triples 0 = A, stacked_period_matrix Δ - stacked_period_matrix 0 = B, derivation_to_triples T = A₀, stacked_period_matrix T = B₀ at *
  have exists_monic_division_degree_bound : ∀ (H : upper_half_plane_relation n ℂ) p, HasDerivAt (fun t : ℂ => h_loc_16503 ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (h_loc_16503 (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (h_loc_16503 (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (h_loc_16503 (A * H * B) p))).const_add (h_loc_16503 (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => h_loc_16503 (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (value_direct_sum_ge_log_card (fun p : K × double_block_equiv n => exists_monic_division_degree_bound _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg h_loc_16503 h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]
end N
end is_admissible_matrix
