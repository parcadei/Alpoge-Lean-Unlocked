module

public import P.NilpotentGeneratorBound_M38940
public import P.ExistsBoundedIndexSpanningFamily_M49664

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

def filtered_field_element {K : Type} [Field K] (W : NormalizedMeasureAction K) {r : ℕ} (B : Fin (r + 1) → FilteredNilpotentGenerators) (ϱ : ℝ≥0)
    (y : W.M.F) : W.M.F :=
  (List.finRange (r + 1)).reverse.foldl (fun x l => exists_annihilator_mod_principal W (B l) ϱ x) y

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem h_arg_10128.polynomial_locus_norm_sum_bound {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, exists_square_parameter_configuration, a => by simp
  | m + 1, f, hf, Z, e, exists_square_parameter_configuration, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := h_arg_10128.polynomial_locus_norm_sum_bound m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.coe_castSucc] using exists_square_parameter_configuration (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := exists_square_parameter_configuration (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem theta_family_weight_bound (S : DerivationEmbeddingInvariance D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, com_125.nonnegative_function_family_bound n (A x)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ x, ∀ μ ∈ ima_100 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → FilteredNilpotentGenerators) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, characteristic_locus → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, characteristic_locus → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (witt_lift_matrix_condition W (G l)) (witt_lift_matrix_condition W (G' l)) ≤ η₁ l)
    {T : characteristic_locus → Θ} {E : characteristic_locus → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, observable_relation T (G' l))
    (hei_109 : ∀ l, observable_relation (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, siegel_uniformization_1 (exi_114 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (h_mem_824 : ∀ l, ∃ y₀ : W.M.F, (B l).power_series_evaluation_condition y₀ ∧
      dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (h_loc_9518 : ∀ l, ∃ z₀ : W.M.F, (B l).uniform_polynomial_criterion W z₀ ∧
      dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (filtered_field_element W B ϱ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)))
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  have h_loc_6021 : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (exists_annihilator_mod_principal W (B l) ϱ a) (exists_annihilator_mod_principal W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold exists_annihilator_mod_principal
    have h1 := dist_translate_scaled_sum (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).exi_106 W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).exi_106 W)
    have h2 := dist_translate_scaled_sum a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set Z : ℕ → W.M.F := fun k => com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω x =>
    if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x with int_109
  have key := h_arg_10128.polynomial_locus_norm_sum_bound (r + 1) (fun l => exists_annihilator_mod_principal W (B l) ϱ) h_loc_6021 Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l)
    (fun l => PrimeResidueField_4.residue_family_distance S hA h_loc_1054 B G hG G' η₁ η₂ h₁ hT hei_109 hU u φ hφ h_mem_824 h_loc_9518 l)
    (Z (r + 1))
  have h_loc_12931 : Z (r + 1) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    simp only [int_109]
    congr 1
    funext ω x
    rw [if_pos x.1.isLt]
  have h_diff : Z 0 = com_125.Cone.homogeneous_mem_span_of_degree_gt S n A E := by
    simp only [int_109, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, h_loc_12931, h_diff] at key
  exact key

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
