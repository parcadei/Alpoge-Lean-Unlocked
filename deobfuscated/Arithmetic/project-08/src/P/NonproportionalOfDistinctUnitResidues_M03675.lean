module

public import P.EventualCoordinateSeparation_M87171

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterValuationData
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : UltrafilterScale} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → prime_residue_family} {z : ρ → ℕ → ℝ}

theorem residue_bounds_update_of_depends_on (h : R.prime_residue_bounds V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.locus_weight_bound (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.prime_residue_bounds (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UltrafilterScale.filtered_model_exponential_bound h α f hf ⟨1, UltrafilterScale.admissible_error_sequence.mono' hs.rank_preserving_evaluation_bound (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ blo_104, ← Real.exp_log blo_104, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem prime_residue_bounds_update_add (h : R.prime_residue_bounds V z) {α γ : ρ} (eva_108 : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.prime_residue_bounds (update V α (V α + V γ)) z :=
  residue_bounds_update_of_depends_on h α (fun _ x => x γ) (fun _ _ _ e => e γ eva_108.symm) (h.specialization_add_smul γ) hle

theorem cone_comparison_update (W : EquivariantCone R) (h : EquivariantCone.Inv_100 R V) {α γ : ρ} (eva_108 : α ≠ γ)
    (hs : ∃ s, R.locus_weight_bound (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, norm_kronecker_eq_mul (fun j => b (α, j)) l ≤ norm_kronecker_eq_mul (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.distinct_residue_family_estimate V α γ 1 1 b eva_108 h.1 h.2 (UltrafilterScale.finite_family_count_const 1) (UltrafilterScale.finite_family_count_const 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure CommonModulusApproximation_1 (R : UltrafilterScale) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  alpha_ne_prime : α ≠ p
  alpha_ne_q : α ≠ q
  indices_ne : α ≠ γ
  exists_coordinate_slice_degree_lt_three : p ≠ q
  q_ne_gamma : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem eventually_log_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1).mono fun _ blo_104 => Real.log_nonneg blo_104

theorem valuation_condition_of_sandwich {x y w : ℕ → ℝ} (hy : R.max_valuation_eq_pow_mul_max_valuation y) (hw : R.max_valuation_eq_pow_mul_max_valuation w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.max_valuation_eq_pow_mul_max_valuation x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem CommonModulusApproximation_1.valuation_of_proportional_products (s : CommonModulusApproximation_1 R u z α p q γ) (h : R.prime_residue_bounds V z) : R.max_valuation_eq_pow_mul_max_valuation fun i => z p i + Real.log (u i) := by
  refine valuation_condition_of_sandwich (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, eventually_log_nonneg] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem CommonModulusApproximation_1.nonproportional_of_distinct_unit_residues (s : CommonModulusApproximation_1 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, eventually_log_nonneg] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem CommonModulusApproximation_1.specialization_add_smul (s : CommonModulusApproximation_1 R u z α p q γ) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (h : R.prime_residue_bounds V z) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.exists_coordinate_slice_degree_lt_three, absurd e.symm s.exists_coordinate_slice_degree_lt_three, rfl]⟩
  have encard_bounded_polynomial_pairs_le : R.WeightedSequenceRelations (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → prime_residue_family) (z p) (z q) Empty.elim u :=
    { finite_index_condition_3 := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      binary_component := s.pair.mono fun _ h => h.1
      pair_condition_1 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      pointwise_measure_bound := h.2.1 q
      size := s.valuation_of_proportional_products h }
  exact encard_bounded_polynomial_pairs_le.locus_weight_smul_add ()

theorem CommonModulusApproximation_1.residue_bounds_update_add (s : CommonModulusApproximation_1 R u z α p q γ) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (h : R.prime_residue_bounds V z) :
    R.prime_residue_bounds (update V α (V α + (algebraic_relation_of_cofinite_specializations u • V p + V q))) z :=
  residue_bounds_update_of_depends_on h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.alpha_ne_prime.symm, e q s.alpha_ne_q.symm])
    (s.specialization_add_smul hu h) s.top

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem valuation_update_affine_relation (hn : 0 < R.n) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (s : CommonModulusApproximation_1 R u z α p q γ) (h : R.prime_residue_bounds V z)
    (hpq : weight_vector_condition (fun j => w (p, j)) fun j => w (q, j)) (h_analytic_3 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (algebraic_relation_of_cofinite_specializations u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.residue_bounds_update_add hu h
  have mul_eq_map_inv_of_inv_eq := W.eventual_coordinate_separation hn hu (hu.2.2 u rfl) h s.exists_coordinate_slice_degree_lt_three s.pair (s.valuation_of_proportional_products h) w hpq
  have back := W.eventual_coordinate_separation hn hu (hu.2.2 u rfl) h' s.exists_coordinate_slice_degree_lt_three s.pair (s.valuation_of_proportional_products h) w hpq
  have pro_100 : EquivariantCone.Inv_100 R (update V p (algebraic_relation_of_cofinite_specializations u • V p + V q)) := by
    have := (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h).finite_polynomial_system_estimate s.exists_coordinate_slice_degree_lt_three (β := algebraic_relation_of_cofinite_specializations u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.specialization_add_smul hu h⟩
    simpa only [one_smul] using this
  have flat := cone_comparison_update W.toEquivariantCone pro_100 s.alpha_ne_prime (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.alpha_ne_prime] using h'.specialization_add_smul α⟩ fun l => by simp only [h_analytic_3, le_refl]
  simp only [PadicComplexValuation.gram_form_eq_quadratic_of_sum, update_of_ne s.alpha_ne_prime.symm, update_of_ne s.alpha_ne_q.symm] at mul_eq_map_inv_of_inv_eq back
  rw [update_self, update_of_ne s.alpha_ne_prime, update_comm s.alpha_ne_prime.symm] at flat
  rw [← back, flat, mul_eq_map_inv_of_inv_eq]

theorem weight_sum_congr (hn : 0 < R.n) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (s : CommonModulusApproximation_1 R u z α p q γ) (h : R.prime_residue_bounds V z)
    (hpq : weight_vector_condition (fun j => w (p, j)) fun j => w (q, j)) (h_analytic_3 : ∀ j, w (α, j) = w (p, j))
    (h_arg_3481 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → prime_residue_family}, R.prime_residue_bounds V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    cone_comparison_update W.toEquivariantCone (.invariant_siegel_family_of_specialization h') s.q_ne_gamma
      ⟨_, by simpa only [update_self] using (prime_residue_bounds_update_add h' s.q_ne_gamma s.low).specialization_add_smul q⟩ fun l => by simp only [h_arg_3481, le_refl]
  have h' := prime_residue_bounds_update_add h s.indices_ne s.nonproportional_of_distinct_unit_residues
  rw [← valuation_update_affine_relation W hn hu s h' hpq h_analytic_3, ← low (s.residue_bounds_update_add hu h'), ← low h,
    ← valuation_update_affine_relation W hn hu s (prime_residue_bounds_update_add h s.q_ne_gamma s.low) hpq h_analytic_3]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.alpha_ne_prime.symm, update_of_ne s.alpha_ne_q.symm, update_of_ne s.indices_ne.symm,
    update_of_ne s.alpha_ne_q, update_of_ne s.exists_coordinate_slice_degree_lt_three, update_comm s.alpha_ne_q]
  congr 1
  abel

end Ari_102.number_field_zeta_condition.UltrafilterValuationData
