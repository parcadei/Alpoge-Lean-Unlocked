module
public import P.EventualCoordinateSeparation_M87171

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterValuationData
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : UltrafilterScale} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → prime_residue_family} {z : ρ → ℕ → ℝ}

theorem residue_bounds_update_of_depends_on (h : R.prime_residue_bounds V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i,
    DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.locus_weight_bound (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.prime_residue_bounds (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UltrafilterScale.filtered_model_exponential_bound h α f hf ⟨1, UltrafilterScale.admissible_error_sequence.mono'
    (UltrafilterScale.locus_weight_bound.rank_preserving_evaluation_bound hs) (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  have : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ blo_104, ← Real.exp_log blo_104, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun _ hω => lt_of_le_of_lt this hω

theorem prime_residue_bounds_update_add (h : R.prime_residue_bounds V z) {α γ : ρ} (eva_108 : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.prime_residue_bounds (update V α (V α +
        V γ)) z :=
  residue_bounds_update_of_depends_on h α (fun _ x => x γ) (fun _ _ _ hx => hx γ eva_108.symm) (UltrafilterScale.prime_residue_bounds.specialization_add_smul h γ)
      hle

theorem cone_comparison_update (W : EquivariantCone R) (h : EquivariantCone.Inv_100 R V) {α γ : ρ} (eva_108 : α ≠ γ)
    (hs : ∃ s, R.locus_weight_bound (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, norm_kronecker_eq_mul (fun j => b (α, j)) l ≤ norm_kronecker_eq_mul (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  simpa only [one_smul] using W.distinct_residue_family_estimate V α γ 1 1 b eva_108 h.1 h.2 (UltrafilterScale.finite_family_count_const 1)
    (UltrafilterScale.finite_family_count_const 1) (.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb

structure CommonModulusApproximation_1 (R : UltrafilterScale) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  alpha_ne_prime : α ≠ p
  alpha_ne_q : α ≠ q
  indices_ne : α ≠ γ
  exists_coordinate_slice_degree_lt_three : p ≠ q
  q_ne_gamma : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) +
      Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem eventually_log_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1).mono fun _ hi => Real.log_nonneg hi

theorem valuation_condition_of_sandwich {x y w : ℕ → ℝ} (hy : R.max_valuation_eq_pow_mul_max_valuation y) (hw : R.max_valuation_eq_pow_mul_max_valuation w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.max_valuation_eq_pow_mul_max_valuation x := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hwc, h] with i h1 h2 using h2.2.trans h1

omit [DecidableEq ρ] in
theorem CommonModulusApproximation_1.valuation_of_proportional_products (s : CommonModulusApproximation_1 R u z α p q γ) (h : R.prime_residue_bounds V z) : R.max_valuation_eq_pow_mul_max_valuation fun i => z p i +
    Real.log (u i) := by
  refine valuation_condition_of_sandwich (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, eventually_log_nonneg (R := R)] with i h1 blo_104
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  constructor <;> linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem CommonModulusApproximation_1.nonproportional_of_distinct_unit_residues (s : CommonModulusApproximation_1 R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤
    z α i := by
  filter_upwards [s.pair, s.top, s.low, eventually_log_nonneg (R := R)] with i h1 h2 h3 blo_104
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  linarith [h1.1]

omit [DecidableEq ρ] in
theorem CommonModulusApproximation_1.specialization_add_smul (s : CommonModulusApproximation_1 R u z α p q γ) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (h : R.prime_residue_bounds V z) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ (Unit ⊕ Empty) ↪ ρ :=
    ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
      rintro (_ | _ | x) (_ | _ | y) hx <;>
        first | rfl | exact absurd hx s.exists_coordinate_slice_degree_lt_three | exact absurd hx.symm s.exists_coordinate_slice_degree_lt_three | exact x.elim | exact
            y.elim⟩
  have hc := h.comp e
  have hP : R.WeightedSequenceRelations (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty →
      prime_residue_family) (z p) (z q) Empty.elim u :=
    { finite_index_condition_3 := by
        convert hc using 1 <;> funext x <;> rcases x with _ | _ | x <;> first | rfl | exact x.elim
      binary_component := s.pair.mono fun _ hi => hi.1
      pair_condition_1 := by filter_upwards [hu.1, s.pair] with i h1 h2 using ⟨h1, h2.2⟩
      depth := hu.2.2 u rfl
      pointwise_measure_bound := h.2.1 q
      size := s.valuation_of_proportional_products h }
  exact hP.locus_weight_smul_add ()

theorem CommonModulusApproximation_1.residue_bounds_update_add (s : CommonModulusApproximation_1 R u z α p q γ) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (h : R.prime_residue_bounds V z) :
    R.prime_residue_bounds (update V α (V α + (algebraic_relation_of_cofinite_specializations u • V p + V q))) z :=
  residue_bounds_update_of_depends_on h α (fun i x => (u i : ℤ) * x p + x q)
    (fun _ _ _ hx => by simp only [hx p s.alpha_ne_prime.symm, hx q s.alpha_ne_q.symm]) (s.specialization_add_smul hu h) s.top

variable {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem valuation_update_affine_relation (hn : 0 < R.n) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (s : CommonModulusApproximation_1 R u z α p q γ) (h : R.prime_residue_bounds V z)
    (hpq : weight_vector_condition (fun j => w (p, j)) fun j => w (q, j)) (h_analytic_3 : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (algebraic_relation_of_cofinite_specializations u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have hV' := s.residue_bounds_update_add hu h
  have e1 := ValuedEquivariantCone.eventual_coordinate_separation W hn hu (hu.2.2 u rfl) h s.exists_coordinate_slice_degree_lt_three s.pair (s.valuation_of_proportional_products h) w hpq
  have e2 := ValuedEquivariantCone.eventual_coordinate_separation W hn hu (hu.2.2 u rfl) hV' s.exists_coordinate_slice_degree_lt_three s.pair (s.valuation_of_proportional_products h) w hpq
  rw [update_of_ne s.alpha_ne_prime.symm, update_of_ne s.alpha_ne_q.symm] at e2
  change W.ν _ (W.K (update V p (algebraic_relation_of_cofinite_specializations u • V p + V q)) w) = _ at e1
  change W.ν _ (W.K (update _ p (algebraic_relation_of_cofinite_specializations u • V p + V q)) w) = _ at e2
  have hG : EquivariantCone.Inv_100 R (update V p (algebraic_relation_of_cofinite_specializations u • V p + V q)) := by
    simpa only [one_smul] using EquivariantCone.Inv_100.finite_polynomial_system_estimate (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h) s.exists_coordinate_slice_degree_lt_three (β := algebraic_relation_of_cofinite_specializations u) (χ :=
        1)
      hu.2.1 (hu.1.mono fun i (hi : 2 ≤ u i) => by simp only [algebraic_relation_of_cofinite_specializations]; omega) ⟨_,
          by rw [one_smul]; exact s.specialization_add_smul hu h⟩
  have spe_100 := cone_comparison_update W.toEquivariantCone hG s.alpha_ne_prime ⟨z α, by
    rw [update_of_ne s.alpha_ne_prime, update_self]
    simpa using UltrafilterScale.prime_residue_bounds.specialization_add_smul hV' α⟩
    (b := w) (fun l => by simp only [h_analytic_3, le_refl])
  rw [update_of_ne s.alpha_ne_prime, update_self, update_comm s.alpha_ne_prime.symm] at spe_100
  rw [← e2, spe_100, e1]

theorem weight_sum_congr (hn : 0 < R.n) (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) (s : CommonModulusApproximation_1 R u z α p q γ) (h : R.prime_residue_bounds V z)
    (hpq : weight_vector_condition (fun j => w (p, j)) fun j => w (q, j)) (h_analytic_3 : ∀ j, w (α, j) = w (p, j))
    (h_arg_3481 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have hA := prime_residue_bounds_update_add h s.indices_ne s.nonproportional_of_distinct_unit_residues
  have hV₁ := prime_residue_bounds_update_add h s.q_ne_gamma s.low
  have hsq : R.locus_weight_bound (V q + V γ) (z q) := by simpa using UltrafilterScale.prime_residue_bounds.specialization_add_smul hV₁ q
  rw [← valuation_update_affine_relation W hn hu s hA hpq h_analytic_3,
    ← cone_comparison_update W.toEquivariantCone (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization (s.residue_bounds_update_add hu hA)) s.q_ne_gamma
      ⟨z q, by simpa [update_of_ne s.alpha_ne_q.symm, update_of_ne s.indices_ne.symm] using hsq⟩ (fun l => by simp
          only [h_arg_3481, le_refl]),
    ← cone_comparison_update W.toEquivariantCone (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h) s.q_ne_gamma ⟨z q, hsq⟩ (fun l => by simp only [h_arg_3481,
        le_refl]),
    ← valuation_update_affine_relation W hn hu s hV₁ hpq h_analytic_3]
  congr 2
  funext δ i ω
  by_cases h_loc_14605 : δ = α
  · subst h_loc_14605
    simp [update_of_ne, s.alpha_ne_q, s.exists_coordinate_slice_degree_lt_three, s.alpha_ne_q.symm, s.alpha_ne_prime.symm]
    ring
  by_cases h_le_4556 : δ = q
  · subst h_le_4556
    simp [update_of_ne, s.alpha_ne_q, s.alpha_ne_q.symm, s.indices_ne.symm]
  simp [update_of_ne, h_loc_14605, h_le_4556]

end Ari_102.number_field_zeta_condition.UltrafilterValuationData
