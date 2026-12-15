module

public import P.PadicComplexValuation_M68977
public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

theorem sum_top_mul {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem paired_integrals_top {n : ℕ} (κ : ℝ) (t : ℝ≥0) : paired_integrals_eq_diagonal n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [paired_integrals_eq_diagonal]
  · simp only [paired_integrals_eq_diagonal, mul_assoc]
    rw [sum_top_mul hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem coordinate_zero_of_ge_length {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : norm_kronecker_eq_mul a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem kronecker_bound_add_single {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : norm_kronecker_eq_mul a l = a l + norm_kronecker_eq_mul a (l + 1) := by
  simp only [norm_kronecker_eq_mul, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem second_derivative_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : norm_kronecker_eq_mul (a + a') l = norm_kronecker_eq_mul a l + norm_kronecker_eq_mul a' l := by
  simp only [norm_kronecker_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem kronecker_quantity_succ_le {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : norm_kronecker_eq_mul a (l + 1) ≤ norm_kronecker_eq_mul a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem top_coordinate_norm_le (n : ℕ) (t : ℝ≥0) (l : ℕ) : norm_kronecker_eq_mul (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using sum_top_mul hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem weight_succ (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem weight_vector_succ (n i : ℕ) : weight_vector_condition (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [weight_succ, second_derivative_add]
  refine ⟨le_self_add, add_le_add le_rfl (top_coordinate_norm_le n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := kronecker_bound_add_single (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (top_coordinate_norm_le n 1 _)
  · rw [coordinate_zero_of_ge_length (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact kronecker_quantity_succ_le _ _

theorem residue_quadratic_form_bound {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * sum_100 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, sum_100, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem sum_min_succ_eq_sum_squares (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem weighted_min_sum_le_cube_div_three (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have eva_108 (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, eva_108, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := sum_min_succ_eq_sum_squares m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)
def Inv_100 {σ : Type} [Fintype σ] (R : UltrafilterScale) (Z : σ → prime_residue_family) : Prop :=
  (∀ α, ∃ z, R.locus_weight_bound (Z α) z) ∧ R.prime_residue_family_condition Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → prime_residue_family}

theorem Inv_100.invariant_siegel_family_of_specialization {z} (h : R.prime_residue_bounds Z z) : Inv_100 R Z :=
  ⟨fun α => ⟨z α, h.specialization_add_smul α⟩, h.residue_family_of_bounds⟩

theorem Inv_100.exists_column_choice_for_det_product (h : Inv_100 R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem Inv_100.comp (h : Inv_100 R Z) (e : τ ↪ σ) : Inv_100 R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.exists_column_choice_for_det_product e⟩

theorem Inv_100.finite_polynomial_system_estimate [DecidableEq σ] (h : Inv_100 R Z) {α γ : σ} (eva_108 : α ≠ γ) {β χ : prime_measure_index_1} (hβ : R.finite_family_count_condition β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.locus_weight_bound (β • Z α + χ • Z γ) z) :
    Inv_100 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.finite_polynomial_system_estimate h.exists_column_choice_for_det_product eva_108 hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem pri_109 (g : ProjectiveVarieties_1) : g • (0 : W.X) = 0 := by
  simpa [MetricConeWithPairing.zero_smul'] using W.smul_comm_1 g 0 0

theorem dist_smul_eq (g : ProjectiveVarieties_1) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.frame_dist_sq_eq_integral, MetricConeWithPairing.frame_dist_sq_eq_integral, W.bilinear_form_smul_invariant_1, W.bilinear_form_smul_invariant_1,
    W.bilinear_form_smul_invariant_1]

theorem kernel_add_eq_convolution (h : Inv_100 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  exact hc ▸ c.weierstrass_operator_add a b

theorem kernel_smul (h : Inv_100 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  exact hc ▸ c.valuation_witness_smul t a

theorem kernel_zero (h : Inv_100 R Z) : W.K Z 0 = 0 := by
  simpa [MetricConeWithPairing.zero_smul'] using W.kernel_smul h 0 0

theorem bilinear_form_eq_sum_min (h : Inv_100 R Z) (a b) : matrix_family_bilinear_form (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.bilinear_form_eq_sum_pairings, residue_quadratic_form_bound]

theorem pairing_eq_sum_min (h : Inv_100 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  rw [← hc, c.dist_comb_sq_eq_gram_sum, residue_quadratic_form_bound]

theorem continuous_invariant_kernel (h : Inv_100 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq Z h.1 h.2
  exact hc ▸ c.continuous_comb

theorem invariant_family_reindex (h : Inv_100 R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.restrict_weights_to_embedding Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem kernel_congr_on_support {Z' : σ → prime_residue_family} (h : Inv_100 R Z) (h' : Inv_100 R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have wed_100 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun eva_108 => hp ⟨⟨p.1, p.2, eva_108⟩, rfl⟩
  rw [W.restrict_weights_to_embedding Z ι a h.1 h.2 wed_100, W.restrict_weights_to_embedding Z' ι a h'.1 h'.2 wed_100,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem kernel_single_coordinate [DecidableEq σ] (h : Inv_100 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have wed_100 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.restrict_weights_to_embedding Z ι _ h.1 h.2 wed_100]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem binary_kernel_sum_eq {X Y : prime_residue_family} (h : Inv_100 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.kernel_add_eq_convolution h, W.kernel_single_coordinate h 0 fun j => a (0, j), W.kernel_single_coordinate h 1 fun j => a (1, j)]
  rfl

theorem zeta_eq_smul_one {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [EquivariantCone.ζ, EquivariantCone.ζ, ← W.kernel_smul (Inv_100.invariant_siegel_family_of_specialization (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem bilinear_form_eq_paired_integrals (h : Inv_100 R Z) (a) (α : σ) :
    matrix_family_bilinear_form (W.K Z a) (W.ζ 1 (Z α)) = paired_integrals_eq_diagonal R.n W.κ fun j => a (α, j) := by
  classical
  rw [EquivariantCone.ζ, ← W.kernel_single_coordinate h α (top R.n 1), W.bilinear_form_eq_sum_min h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem zeta_size_eq_mul_sqrt {X z} (h : R.locus_weight_bound X z) (t : ℝ≥0) : isi_100 (W.ζ t X) = t * √W.determinant_product_equations_of_fintype := by
  have h2 : isi_100 (W.ζ 1 X) ^ 2 = W.determinant_product_equations_of_fintype := by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum]
    have := W.bilinear_form_eq_paired_integrals (Inv_100.invariant_siegel_family_of_specialization (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [paired_integrals_top, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.zeta_eq_smul_one h, MetricConeWithPairing.gauss_valuation_smul, ← h2, Real.sqrt_sq dist_nonneg]

theorem filtration_functional_add (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem degree_zero_1 : W.D 0 = 0 := by
  simpa [MetricConeWithPairing.zero_smul'] using W.density_shift_smul 0 0

theorem weighted_local_contribution_bound {z : σ → ℕ → ℝ} (h : ∀ α, R.locus_weight_bound (Z α) (z α)) (hi : R.prime_residue_family_condition Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, paired_integrals_eq_diagonal R.n W.κ (fun j => a (α, j)) * R.hom_100 (z α) := by
  classical
  have hf : Inv_100 R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.kernel_zero hf, W.degree_zero_1]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.kernel_add_eq_convolution hf]
    exact (W.filtration_functional_add _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.kernel_single_coordinate hf α fun j => a (α, j))).trans_le
        (W.functional_single_family_le (Z α) (z α) (fun j => a (α, j)) (h α))

theorem exi_104 {Z' : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.residue_families_compatible Z Z') :
    ∃ g : ProjectiveVarieties_1, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.locus_weight_bound (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UltrafilterScale.exists_compatible_translate l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.smul_kernel_eq _ g a hy]
  refine W.kernel_eq_of_local_equiv _ _ a (fun γ => ?_) (fun γ i => (PrimeLocalAnalysis.Loc.wei_100 (l' · i)).comp (f γ i))
    fun γ => UltrafilterScale.residue_family_compatible.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, UltrafilterScale.prime_residue_bounds.smul hy g⟩

end EquivariantCone

end Ari_102.number_field_zeta_condition
