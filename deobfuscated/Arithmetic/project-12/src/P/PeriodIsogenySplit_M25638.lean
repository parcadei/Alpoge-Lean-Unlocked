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
  rw [← split_comp_symm_eq_update_update eva_108, ← split_comp_symm_eq_update_update eva_108]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, int_109.1 δ]

theorem weighted_sequence_pair_bound (hn : 0 < R.n) (h : (PadicComplexValuation.fin u).AffineRelationSystem R) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hP : R.WeightedSequenceRelations (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : FiniteSystemHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + algebraic_relation_of_cofinite_specializations u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, log_height_le_of_size_bound, -, h_mem_2075⟩ := hP.weighted_sequence_vanishing_bounds
  have hL := hP.weighted_bound_of_sequence_relations ()
  have pro_100 := (Inv_100.invariant_siegel_family_of_specialization int_109).finite_polynomial_system_estimate eva_108 (β := 1) (χ := algebraic_relation_of_cofinite_specializations u) (UltrafilterScale.finite_family_count_const 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at pro_100
  refine vanishing_bound_eq W hn h hP.depth int_109 eva_108 (hP.binary_component.mono fun _ h => h.ge) log_height_le_of_size_bound hdt hw hL h_mem_2075 (int_109.specialization_add_smul γ) rfl
    (by rw [Function.update_eq_self]; rfl) pro_100.2 ?_ rfl
  have un := period_isogeny_split int_109 eva_108 (hL.1 ()) (int_109.1 γ) hP.homogeneous_difference_bound
  rwa [Function.update_eq_self] at un

theorem weighted_sequence_residue_bound (hn : 0 < R.n) (h : (PadicComplexValuation.inf u).AffineRelationSystem R) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hP : R.WeightedSequenceRelations (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : FiniteSystemHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (algebraic_relation_of_cofinite_specializations u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, log_height_le_of_size_bound, h_mem_2075, -⟩ := hP.weighted_sequence_vanishing_bounds
  have hL := hP.locus_weight_smul_add ()
  have pro_100 : Inv_100 R (Function.update (Function.update Z γ (Z α)) α (algebraic_relation_of_cofinite_specializations u • Z α + Z γ)) := by
    have bivariate_polynomial_transform_4 := ((Inv_100.invariant_siegel_family_of_specialization int_109).comp (Equiv.swap α γ).toEmbedding).finite_polynomial_system_estimate eva_108 (β := 1) (χ := algebraic_relation_of_cofinite_specializations u)
      (UltrafilterScale.finite_family_count_const 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert bivariate_polynomial_transform_4 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, eva_108.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine vanishing_bound_eq W hn h hP.depth int_109 eva_108 (hP.binary_component.mono fun _ h => h.ge) log_height_le_of_size_bound hdt hw hL h_mem_2075 (int_109.specialization_add_smul α) log_height_le_of_size_bound
    rfl pro_100.2 (period_isogeny_split int_109 eva_108 (hL.1 ()) (int_109.1 α) hP.homogeneous_residue_difference) ?_
  have finite_polynomial_system_estimate := W.distinct_residue_family_estimate _ γ α (-algebraic_relation_of_cofinite_specializations u) 1 w eva_108.symm pro_100.1 pro_100.2 h.2.1.exi_106 (UltrafilterScale.finite_family_count_const 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [eva_108.symm] using int_109.specialization_add_smul γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) finite_polynomial_system_estimate
  rw [Function.update_comm eva_108, Function.update_idem]
  simp [eva_108.symm, PadicComplexValuation.gram_form_eq_quadratic_of_sum]

end Ari_102.number_field_zeta_condition.FiniteAverages_3
