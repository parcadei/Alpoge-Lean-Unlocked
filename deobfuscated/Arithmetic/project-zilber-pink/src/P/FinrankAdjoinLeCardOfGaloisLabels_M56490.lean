import P.ExistsMonicDivisionDegreeBound_M01006
import P.ValueDirectSumGeLogCard_M02817
import P.ExistsComplexLatticeRealization_M51579

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MultivariatePolynomialRelations
open Matrix Complex SiegelGeometry Filter Topology Metric MvPolynomial is_admissible_matrix.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem total_degree_bind_le_mul_1 {σ τ : Type} {f : σ → MvPolynomial τ ℂ} {P : MvPolynomial σ ℂ} {a b : ℕ} (hP : P.totalDegree ≤ a)
    (hf : ∀ i, (f i).totalDegree ≤ b) : (bind₁ f P).totalDegree ≤ a * b := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hP)
theorem total_degree_matrix_mul_le {σ l m n : Type} [Fintype m] {A : Matrix l m (MvPolynomial σ ℂ)} {B : Matrix m n (MvPolynomial σ ℂ)} {a b : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ a) (h' : ∀ i j, (B i j).totalDegree ≤ b) (i : l) (j : n) :
    ((A * B) i j).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (h i k) (h' k j))
theorem GeneratedDegreeBound.finrank_adjoin_le_card_of_galois_labels {σ : Type} {a : ℕ} {P : MvPolynomial σ ℂ} (h : GeneratedDegreeBound a fun x => eval x P) : P.totalDegree ≤ a :=
  let ⟨_, q, e⟩ := h
  MvPolynomial.funext e ▸ q

open is_admissible_matrix.CompactChartedSpace in
theorem exists_equations_for_rank_bound (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ) : ∃ (L : Type) (P : L → MvPolynomial (ι × κ) ℂ),
    (∀ l, (P l).totalDegree ≤ μ + 1) ∧
    ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x)) := by
  refine ⟨(Fin (μ + 1) → ι → ℂ) × ((κ → ℂ) →ₗ[ℂ] Fin (μ + 1) → ℂ), fun p => (o153732 p.1 p.2).det, fun p => GeneratedDegreeBound.finrank_adjoin_le_card_of_galois_labels ?_,
    fun x => ⟨⟨fun h => by_contra fun c => ?_, fun h p => eval_det_eq_zero_of_rank_le p.1 p.2 x h⟩, fun e y h a ha => by_contra fun c => ?_⟩⟩
  · simp only [det_apply', map_sum, map_mul, map_prod, map_intCast]
    exact GeneratedDegreeBound.pol_100 fun s => ((GeneratedDegreeBound.const (a := 0) _).mul (GeneratedDegreeBound.witt_filtration_finset_prod (a := 1) fun i => ⟨o153732 p.1 p.2 (s i) i,
      totalDegree_finsetSum_le fun e _ => (isHomogeneous_C_mul_X _ _).totalDegree_le, fun _ => rfl⟩)).mono (by omega)
  · obtain ⟨A, hA⟩ := exists_independent_linear_combinations x (not_le.1 c)
    obtain ⟨L, hL⟩ := analytic_injective_derivative_estimate hA
    have : eval (fun e => x e.1 e.2) (o153732 A L).det = 0 := h (A, L)
    rw [RingHom.map_det, show (eval fun e => x e.1 e.2).mapMatrix (o153732 A L) = 1 from Matrix.ext fun k l =>
      (eval_linear_row_polynomial A L x k l).trans (by rw [hL, one_apply, Pi.single_apply]; simp only [eq_comm]), det_one] at this
    exact one_ne_zero this
  · obtain ⟨A, hA⟩ := exists_independent_linear_combinations x e.ge
    obtain ⟨L, hL⟩ := analytic_injective_derivative_estimate (hA.finCons fun m => c (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m))
    have e1 : ∀ l, eval (fun e => x e.1 e.2) (o153732 (Fin.cons a A) L 0 l) = 0 := fun l => by
      rw [eval_linear_row_polynomial, Fin.cons_zero, ha, map_zero]; rfl
    have e2 : ∀ l, exists_monic_division_degree_bound (fun e => x e.1 e.2) (fun e => y e.1 e.2) (o153732 (Fin.cons a A) L 0 l) = if l = 0 then 1 else 0 :=
      fun l => (eval_linear_form_eq _ _ _).trans ((eval_linear_row_polynomial (Fin.cons a A) L y 0 l).trans
        ((congrFun (hL 0) l).trans (Pi.single_apply _ _ _)))
    have spe_100 : (eval fun e => x e.1 e.2).mapMatrix ((o153732 (Fin.cons a A) L).submatrix Fin.succ Fin.succ) = 1 :=
      Matrix.ext fun k l => (eval_linear_row_polynomial (Fin.cons a A) L x k.succ l.succ).trans ((congrFun (hL k.succ) l.succ).trans (by
        rw [one_apply, Pi.single_apply]; simp only [Fin.succ_inj, eq_comm]))
    have : exists_monic_division_degree_bound (fun e => x e.1 e.2) (fun e => y e.1 e.2) (o153732 (Fin.cons a A) L).det = 0 := h (Fin.cons a A, L)
    simp only [det_succ_row_zero, map_sum, deriv_mul_eventually, map_mul, e1, e2, mul_zero, zero_mul,
      add_zero, zero_add, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
      RingHom.map_det, spe_100] at this
    simp at this

theorem exists_bounded_defining_equations (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type)
    (R : L → MvPolynomial ((K × power_series_order_ideal n × power_series_order_ideal n) ⊕ double_block_equiv n) ℂ), (∀ l, (R l).totalDegree ≤ (μ + μ' + 1) * 3) ∧ ∀ d T,
    ((∀ l, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) (R l) = 0) ↔ finite_evaluation_comparison (exists_limit_polynomial_system d) T ≤ μ ∧ matrix_comparison_of_valuative_condition (exists_limit_polynomial_system d) T ≤ μ') ∧ (finite_evaluation_comparison (exists_limit_polynomial_system d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (zpow_mul_mem_padic_int_iff (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ exists_limit_polynomial_system d, derivation_to_triples T * Y * stacked_period_matrix T = 0 →
        (derivation_to_triples Δ - derivation_to_triples 0) * Y * stacked_period_matrix T + derivation_to_triples T * Y * (stacked_period_matrix Δ - stacked_period_matrix 0) ∈
          Submodule.span ℂ ((fun A : upper_half_plane_relation n ℂ => derivation_to_triples T * A * stacked_period_matrix T) '' exists_limit_polynomial_system d)) := by
  obtain ⟨n₀, P₀, d₀, h₀⟩ := exists_equations_for_rank_bound K (double_block_equiv n) μ
  obtain ⟨n₁, P₁, d₁, h₁⟩ := exists_equations_for_rank_bound K (Fin n × power_series_order_ideal n ⊕ power_series_order_ideal n × Fin n) μ'
  obtain ⟨L', R', H', ⟨inst_normalized_inverse_data_linear, hypersurface_presentation_inr, h_diff_67⟩, e⟩ : ∃ (L' : Matrix (Fin n) (power_series_order_ideal n) _) (R' : Matrix (power_series_order_ideal n) (Fin n) _) (H' : K → upper_half_plane_relation n _),
      ((∀ i j, totalDegree (L' i j) ≤ 1) ∧ (∀ i j, totalDegree (R' i j) ≤ 1) ∧ ∀ k i j, totalDegree (H' k i j) ≤ 1) ∧ ∀ d T,
      L'.map (eval (Sum.elim d (zpow_mul_mem_padic_int_iff T))) = derivation_to_triples T ∧ R'.map (eval (Sum.elim d (zpow_mul_mem_padic_int_iff T))) = stacked_period_matrix T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (zpow_mul_mem_padic_int_iff T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), ⟨by
        rintro i (j | j) <;> simp [one_apply, apply_ite totalDegree], by
        rintro (i | i) j <;> simp [one_apply, apply_ite totalDegree], fun _ _ _ => (totalDegree_X _).le⟩, fun d T => ⟨by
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
  refine ⟨_, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), Sum.rec
      (fun l => (total_degree_bind_le_mul_1 (d₀ l) fun p => total_degree_matrix_mul_le (total_degree_matrix_mul_le inst_normalized_inverse_data_linear (h_diff_67 _)) hypersurface_presentation_inr _ _).trans (by omega))
      (fun l => (total_degree_bind_le_mul_1 (b := 1 + 1) (d₁ l) fun ⟨_, q⟩ => by
        cases q
        exacts [total_degree_matrix_mul_le inst_normalized_inverse_data_linear (h_diff_67 _) _ _, total_degree_matrix_mul_le (h_diff_67 _) hypersurface_presentation_inr _ _]).trans (by omega)), fun d T => ?_⟩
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

end is_admissible_matrix.MultivariatePolynomialRelations
