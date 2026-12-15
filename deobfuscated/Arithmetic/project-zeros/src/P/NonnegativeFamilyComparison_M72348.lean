module

public import P.PolynomialLocusNormSumBound_M98809
public import P.UniformCompInjective_M28576

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem nonnegative_family_comparison_1 (S : DerivationEmbeddingInvariance D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, com_125.nonnegative_function_family_bound n (A x)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ x, ∀ μ ∈ ima_100 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → FilteredNilpotentGenerators) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, characteristic_locus → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, characteristic_locus → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (witt_lift_matrix_condition W (G l)) (witt_lift_matrix_condition W (G' l)) ≤ η₁ l)
    {V : characteristic_locus → Θ} {E : characteristic_locus → ι → ZMod (p ^ n)} (h_le_6567 : siegel_uniformization_1 (exi_114 E V))
    (hei_109 : ∀ l, observable_relation (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, siegel_uniformization_1 (exi_114 (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → observable_relation (fun ω => φ x (V ω) (E ω)) (G' l))
    (h_mem_824 : ∀ l, ∃ y₀ : W.M.F, (B l).power_series_evaluation_condition y₀ ∧
      dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (h_loc_9518 : ∀ l, ∃ z₀ : W.M.F, (B l).uniform_polynomial_criterion W z₀ ∧
      dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (filtered_field_element W B ϱ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have h_loc_6021 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (exists_annihilator_mod_principal W (B l) ϱ a) (exists_annihilator_mod_principal W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold exists_annihilator_mod_principal
    have h1 := dist_translate_scaled_sum (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).exi_106 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).exi_106 W)
    have h2 := dist_translate_scaled_sum a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → characteristic_locus → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have h_loc_8730 : ∀ k, siegel_uniformization_1 (M k) := by
    intro k
    have h := ReductionMeasure.finite_box_estimate rk h_le_6567 (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have h_loc_14607 : siegel_uniformization_1 fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    ReductionMeasure.finite_box_estimate rk h_le_6567 u φ hφ
  set Z : ℕ → W.M.F := fun k => com_125.Cone.homogeneous_mem_span_of_degree_gt S n A (M k) with int_109
  have exists_square_parameter_configuration : ∀ l : Fin (r + 1), dist (exists_annihilator_mod_principal W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => ReductionMeasure.even_theta_filter_estimate S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (h_loc_8730 k)
    have h_loc_17071 : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have h_loc_29 : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have h_loc_16467 : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have h_loc_1101 : bou_100 (G' l) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine bou_100.mono (com_125.Cone.bounded_parameter_of_uniform S (fun x => hA x)
        (ReductionMeasure.uniform_comp_injective (fun x => rk x < l) h_loc_14607)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (hei_109 l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := nilpotent_generator_bound S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => h_loc_1054 x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, h_loc_1101, by rw [dist_self]⟩ (h_mem_824 l) (h_loc_9518 l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [int_109]
      rw [sp, h_loc_17071 _ (Nat.le_succ _), h_loc_16467]
    have e0 : Z l = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [int_109]
      rw [sp, h_loc_17071 _ le_rfl, h_loc_29]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := ReductionMeasure.polynomial_locus_norm_sum_bound (r + 1) (fun l => exists_annihilator_mod_principal W (B l) ϱ) h_loc_6021 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) exists_square_parameter_configuration (Z (r + 1))
  have h_loc_12931 : Z (r + 1) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [int_109, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have h_diff : Z 0 = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E := by
    simp only [int_109, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, h_loc_12931, h_diff] at key
  exact key

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation
