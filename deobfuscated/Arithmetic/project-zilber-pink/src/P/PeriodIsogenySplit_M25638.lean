module
public import P.WeightBoundOfLogSeparation_M24342

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteAverages_3

open EquivariantCone

variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem period_isogeny_split (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {L Y : prime_residue_family} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.PeriodIsogenyData (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : FiniteSystemHypotheses α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.hom_100 (z δ)))) :
    R.PeriodIsogenyData (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.hom_100 (z δ)) γ q) α p) := by
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ FiniteSystemHypotheses α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : FiniteSystemHypotheses α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, int_109.1 δ i]
  have hc := h.comp hl (split eva_108).symm.toEmbedding
  rwa [split_comp_symm_eq_update_update eva_108 L Y Z, split_comp_symm_eq_update_update eva_108 p q fun δ => R.hom_100 (z δ)] at hc

theorem weighted_sequence_pair_bound (hn : 0 < R.n) (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hP : R.WeightedSequenceRelations (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : FiniteSystemHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, log_height_le_of_size_bound, -, h_mem_2075⟩ := hP.weighted_sequence_vanishing_bounds
  have hi : R.prime_residue_family_condition (Function.update (Function.update Z γ (Z γ)) α (Z α + algebraic_relation_of_cofinite_specializations u • Z γ)) := by
    have hs := int_109.residue_family_of_bounds.finite_polynomial_system_estimate int_109.1 eva_108 (β := 1) (χ := algebraic_relation_of_cofinite_specializations u) (UltrafilterScale.finite_family_count_const 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := period_isogeny_split int_109 eva_108 ((hP.weighted_bound_of_sequence_relations ()).1 ()) (int_109.1 γ) hP.homogeneous_difference_bound
  exact vanishing_bound_eq W hn h hP.depth int_109 eva_108 (hP.binary_component.mono fun i hi => hi.ge) log_height_le_of_size_bound hdt hw
    (hP.weighted_bound_of_sequence_relations ()) h_mem_2075 (int_109.specialization_add_smul γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem weighted_sequence_residue_bound (hn : 0 < R.n) (h : (PadicComplexValuation.inf u).AffineRelationSystem R) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hP : R.WeightedSequenceRelations (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : FiniteSystemHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (algebraic_relation_of_cofinite_specializations u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, log_height_le_of_size_bound, h_mem_2075, -⟩ := hP.weighted_sequence_vanishing_bounds
  have hL := hP.locus_weight_smul_add ()
  set F := Function.update (Function.update Z γ (Z α)) α (algebraic_relation_of_cofinite_specializations u • Z α + Z γ) with h_loc_13165
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne eva_108.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.prime_residue_family_condition F := by
    have hc := int_109.residue_family_of_bounds.comp int_109.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.finite_polynomial_system_estimate (fun δ i => ?_) eva_108 (β := 1) (χ := algebraic_relation_of_cofinite_specializations u) (UltrafilterScale.finite_family_count_const 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne eva_108.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact int_109.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact int_109.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact int_109.1 δ i
  have hFs : ∀ δ, ∃ y, R.locus_weight_bound (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [h_loc_13165, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [h_loc_13165, Function.update_of_ne hα, Function.update_self]; exact int_109.specialization_add_smul α⟩
    · exact ⟨_, by rw [h_loc_13165, Function.update_of_ne hα, Function.update_of_ne hγ]; exact int_109.specialization_add_smul δ⟩
  have e2 : (-algebraic_relation_of_cofinite_specializations u) • F γ + (1 : prime_measure_index_1) • F α = Z γ := by
    rw [h_loc_13165, Function.update_of_ne eva_108.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have spe_100 : Function.update F γ ((-algebraic_relation_of_cofinite_specializations u) • F γ + (1 : prime_measure_index_1) • F α) =
      Function.update Z α (algebraic_relation_of_cofinite_specializations u • Z α + Z γ) := by
    rw [e2, h_loc_13165, Function.update_comm eva_108.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne eva_108.symm _ _).symm
  have hK : W.K (Function.update Z α (algebraic_relation_of_cofinite_specializations u • Z α + Z γ)) w = W.K F w := by
    rw [← spe_100]
    refine W.distinct_residue_family_estimate F γ α (-algebraic_relation_of_cofinite_specializations u) 1 w eva_108.symm hFs hi h.2.1.exi_106 (UltrafilterScale.finite_family_count_const 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact int_109.specialization_add_smul γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := period_isogeny_split int_109 eva_108 (hL.1 ()) (int_109.1 α) hP.homogeneous_residue_difference
  exact vanishing_bound_eq W hn h hP.depth int_109 eva_108 (hP.binary_component.mono fun i hi => hi.ge) log_height_le_of_size_bound hdt hw
    hL h_mem_2075 (int_109.specialization_add_smul α) log_height_le_of_size_bound rfl hi hu hK

end Ari_102.number_field_zeta_condition.FiniteAverages_3
