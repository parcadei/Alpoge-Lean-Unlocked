module

public import P.PadicComplexValuation_M68977
public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

theorem sum_top_mul {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem paired_integrals_top {n : ℕ} (κ : ℝ) (t : ℝ≥0) : paired_integrals_eq_diagonal n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [paired_integrals_eq_diagonal]
  | succ m => simpa [paired_integrals_eq_diagonal, mul_assoc] using sum_top_mul m.succ_pos t fun j => (j + 1) * κ
theorem coordinate_zero_of_ge_length {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : norm_kronecker_eq_mul a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem kronecker_bound_add_single {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : norm_kronecker_eq_mul a l = a l + norm_kronecker_eq_mul a (l + 1) := by
  rw [norm_kronecker_eq_mul, norm_kronecker_eq_mul, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem second_derivative_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : norm_kronecker_eq_mul (a + a') l = norm_kronecker_eq_mul a l + norm_kronecker_eq_mul a' l := by
  rw [norm_kronecker_eq_mul, norm_kronecker_eq_mul, norm_kronecker_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem top_coordinate_norm_le (n : ℕ) (t : ℝ≥0) (l : ℕ) : norm_kronecker_eq_mul (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [norm_kronecker_eq_mul]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using sum_top_mul hn t fun _ => 1
theorem weight_succ (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem weight_vector_succ (n i : ℕ) : weight_vector_condition (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, norm_kronecker_eq_mul (wt n (i + 1)) l ≤ norm_kronecker_eq_mul (wt n i) l + 1 := fun l => by
    rw [weight_succ, second_derivative_add]
    exact add_le_add le_rfl (top_coordinate_norm_le n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [weight_succ, second_derivative_add]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := kronecker_bound_add_single (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [coordinate_zero_of_ge_length _ h]
      exact zero_le
theorem residue_quadratic_form_bound {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * sum_100 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, sum_100, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem sum_min_succ_eq_sum_squares (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem weighted_min_sum_le_cube_div_three (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := sum_min_succ_eq_sum_squares m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)
def Inv_100 {σ : Type} [Fintype σ] (R : UltrafilterScale) (Z : σ → prime_residue_family) : Prop := (∀ α, ∃ z, R.locus_weight_bound (Z α) z) ∧ R.prime_residue_family_condition Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → prime_residue_family}
theorem Inv_100.invariant_siegel_family_of_specialization {z} (h : R.prime_residue_bounds Z z) : Inv_100 R Z := ⟨fun α => ⟨_, h.specialization_add_smul α⟩, h.residue_family_of_bounds⟩
theorem Inv_100.exists_column_choice_for_det_product (h : Inv_100 R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem Inv_100.comp (h : Inv_100 R Z) (e : τ ↪ σ) : Inv_100 R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.exists_column_choice_for_det_product e⟩
theorem Inv_100.finite_polynomial_system_estimate [DecidableEq σ] (h : Inv_100 R Z) {α γ : σ} (eva_108 : α ≠ γ) {β χ : prime_measure_index_1} (hβ : R.finite_family_count_condition β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.locus_weight_bound (β • Z α + χ • Z γ) z) :
    Inv_100 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.finite_polynomial_system_estimate h.exists_column_choice_for_det_product eva_108 hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem pri_109 (g : ProjectiveVarieties_1) : g • (0 : W.X) = 0 := by
  rw [← MetricConeWithPairing.zero_smul' (0 : W.X), W.smul_comm_1, MetricConeWithPairing.zero_smul', MetricConeWithPairing.zero_smul']
theorem dist_smul_eq (g : ProjectiveVarieties_1) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.frame_dist_sq_eq_integral, MetricConeWithPairing.frame_dist_sq_eq_integral, W.bilinear_form_smul_invariant_1, W.bilinear_form_smul_invariant_1, W.bilinear_form_smul_invariant_1]
theorem kernel_zero (h : Inv_100 R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.valuation_witness_zero]
theorem kernel_add_eq_convolution (h : Inv_100 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.weierstrass_operator_add]
theorem kernel_smul (h : Inv_100 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.valuation_witness_smul]
theorem bilinear_form_eq_sum_min (h : Inv_100 R Z) (a b) : matrix_family_bilinear_form (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.bilinear_form_eq_sum_pairings, residue_quadratic_form_bound]
theorem pairing_eq_sum_min (h : Inv_100 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.dist_comb_sq_eq_gram_sum, residue_quadratic_form_bound]
theorem continuous_invariant_kernel (h : Inv_100 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  exact hc ▸ c.continuous_comb
theorem invariant_family_reindex (h : Inv_100 R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.restrict_weights_to_embedding Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem kernel_congr_on_support {Z' : σ → prime_residue_family} (h : Inv_100 R Z) (h' : Inv_100 R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra eva_108
    exact hp ⟨⟨p.1, p.2, eva_108⟩, rfl⟩
  rw [W.restrict_weights_to_embedding Z i a h.1 h.2 off, W.restrict_weights_to_embedding Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem kernel_single_coordinate [DecidableEq σ] (h : Inv_100 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.restrict_weights_to_embedding Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem binary_kernel_sum_eq {X Y : prime_residue_family} (h : Inv_100 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.kernel_add_eq_convolution h, W.kernel_single_coordinate h 0 fun j => a (0, j), W.kernel_single_coordinate h 1 fun j => a (1, j)]
  rfl
theorem zeta_eq_smul_one {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.kernel_smul (Inv_100.invariant_siegel_family_of_specialization h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem bilinear_form_eq_paired_integrals (h : Inv_100 R Z) (a) (α : σ) : matrix_family_bilinear_form (W.K Z a) (W.ζ 1 (Z α)) = paired_integrals_eq_diagonal R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.kernel_single_coordinate h α (top R.n 1), W.bilinear_form_eq_sum_min h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := sum_top_mul j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem zeta_size_eq_mul_sqrt {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : isi_100 (W.ζ t X) = t * √W.determinant_product_equations_of_fintype := by
  have one : isi_100 (W.ζ 1 X) ^ 2 = W.determinant_product_equations_of_fintype := by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum]
    exact (W.bilinear_form_eq_paired_integrals (Inv_100.invariant_siegel_family_of_specialization h) _ ()).trans ((paired_integrals_top _ _).trans (one_mul _))
  rw [W.zeta_eq_smul_one h, MetricConeWithPairing.gauss_valuation_smul, ← one, Real.sqrt_sq dist_nonneg]
theorem filtration_functional_add (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem degree_zero_1 : W.D 0 = 0 := by
  rw [← MetricConeWithPairing.zero_smul' (0 : W.X), W.density_shift_smul, NNReal.coe_zero, zero_mul]
theorem weighted_local_contribution_bound {z : σ → ℕ → ℝ} (h : ∀ α, R.locus_weight_bound (Z α) (z α)) (hi : R.prime_residue_family_condition Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, paired_integrals_eq_diagonal R.n W.κ (fun j => a (α, j)) * R.hom_100 (z α) := by
  classical
  have int_109 : Inv_100 R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, paired_integrals_eq_diagonal R.n W.κ (fun j => a (α, j)) * R.hom_100 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.kernel_zero int_109)).trans W.degree_zero_1).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.kernel_add_eq_convolution int_109, W.kernel_single_coordinate int_109 α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.filtration_functional_add _ _).trans (add_le_add (W.functional_single_family_le _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem exi_104 {Z' : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.residue_families_compatible Z Z') :
    ∃ g : ProjectiveVarieties_1, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.locus_weight_bound (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UltrafilterScale.exists_compatible_translate l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.smul_kernel_eq _ g a hf]
  exact W.kernel_eq_of_local_equiv _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (PrimeLocalAnalysis.Loc.wei_100 fun α => l' α i).comp (f γ i)) fun γ => UltrafilterScale.residue_family_compatible.comp hg (f γ)
end EquivariantCone

end Ari_102.number_field_zeta_condition
