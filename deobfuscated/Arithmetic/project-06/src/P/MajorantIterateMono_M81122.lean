module
public import P.NumberFieldPolynomialCondition_M04412
public import P.ExistsNonzeroIntegerSpecialization_M67862
public import P.PullbackLinearOperator_M34589
public import P.MultivariatePolynomialCriterion_M23931

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
namespace single_step_lift_bound
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.local_taylor_congruence w_arith.V.local_taylor_congruence.PolynomialWeights w_arith.V.local_taylor_congruence.Affine
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition (homogeneous_witness_in_threshold_ideal)
open w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1 (recursive_quadratic_bound multivariate_polynomial_criterion_23)

theorem analytic_coordinate_degree_estimate {s n k κ : ℕ} (clear : mv_polynomial_degree_condition_3) (hn : 0 < n)
    (hκ : homogeneous_witness_in_threshold_ideal ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : AnalyticCoordinateData K n (Fin s)) (h_ne_zero_368 : Q ≠ 0) (h_mem_811 : Q ∈ weight_filtration_1 p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → Mat_100 fun _ : Fin s => n) (A : Fin m → AnalyticCoordinateData K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ disjoint_average_norm_dist_bounds p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_filtration_1 p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, h_arg_6595, nonvanishing_on_closed_ball_of_frequently⟩ := clear p K (Fin s) n k Q hn h_mem_811
  have h_loc_22762 : ev K _ (analytic_witt_lift p K s n) Qs = Q := by
    have h1 := nonvanishing_on_closed_ball_of_frequently (AnalyticCoordinateData K n (Fin s)) 1 (exists_universal_support_polynomial p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, eval_elimination_coordinate] at h1
    exact h1
  have h_ne_zero_758 : Qs ≠ 0 := fun h => h_ne_zero_368 (by rw [← h_loc_22762, h, map_zero])
  obtain ⟨h, δ, log_height_linear_family, hhom, h_loc_10344, h_loc_11879⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_ne_zero_758 h_arg_6595 le_rfl
  have hlo_136 := exists_filtered_derivative_representation h_arg_6595 (homogeneous_transform_mem (fun _ => hn) hhom) h_loc_11879
  obtain ⟨T, hT⟩ : ∃ T : Set (AnalyticCoordinateData K n (Fin s)), T = {x | ∃ J : Mat_100 fun _ : Fin s => n,
      finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : Mat_100 fun _ : Option (Fin s) => n, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weight_filtration_1 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (analytic_witt_lift p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := multi_index_weight_le (p := p) hn hI'
    obtain ⟨t, c, parabolic_lie_automorphism_exp_of_nilpotent_ad, hc⟩ := witt_coordinate_evaluation_relation (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) nonvanishing_on_closed_ball_of_frequently I (by push_cast at hw ⊢; linarith)
    rw [map_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_loc_7048 : c J = 0
    · rw [h_loc_7048, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_loc_7048
    have hA' : A ∈ weight_filtration_1 p _ K 1 (κ : ℝ) := mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hA a ha).trans (by exact_mod_cast h_loc_10344)
    have h1 : c J ∈ weight_filtration_1 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := mem_weight_filtration_of_le_1 hn hcF (hJI.trans hw)
    have h2 := mul_mem_weight_filtration_add_2 h1 (witt_lift_preserves_weight hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (rank_le_of_weight_bound hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (analytic_witt_lift p K s n) A, mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (analytic_witt_lift p K s n) (disjoint_average_norm_dist_bounds p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (analytic_witt_lift p K s n)).toLinearMap)).2 ?_ hlo_136
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [specialization_average_bound hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mat_100 fun _ : Fin s => n, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : AnalyticCoordinateData K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J blo_104 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, exists_nonzero_integer_specialization K s h, dehomogenize_ne_zero hhom log_height_linear_family,
    (specialization_total_degree_le_3 hhom).trans (h_loc_10344.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨blo_104 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem reduced_gram_coordinate_bound (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem le_iterate_of_growth (hG : Num_100 G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := reduced_gram_coordinate_bound hG (G^[d] b)
    nlinarith

theorem maj_100 (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact le_iterate_of_growth hG d _

theorem degree_growth_le_iterate (hG : Num_100 G) (S N : ℕ) : recursive_quadratic_bound S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := reduced_gram_coordinate_bound hG N
      nlinarith
    show max N (recursive_quadratic_bound S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((le_iterate_of_growth hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem degree_growth_add_le_jump (hG : Num_100 G) (s n k : ℕ) :
    recursive_quadratic_bound ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ jump_1 G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have h_loc_1919 := reduced_gram_coordinate_bound hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : recursive_quadratic_bound S (n * k) ≤ G^[S + 2] b := by
    refine (degree_growth_le_iterate hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact maj_100 hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := reduced_gram_coordinate_bound hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := maj_100 hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : recursive_quadratic_bound S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := reduced_gram_coordinate_bound hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have root_relations : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (maj_100 hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (maj_100 hG root_relations b)

end single_step_lift_bound

open single_step_lift_bound in
theorem single_step_lift_bound_holds : single_step_lift_bound := by
  intro clear G G' blo_104 s n k hn
  refine ⟨w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.recursive_quadratic_bound ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (degree_growth_add_le_jump blo_104.1 s n k).trans (blo_104.2 _), ?_⟩
  intro p _ hp K _ _ _ Q h_ne_zero_368 h_mem_811
  exact analytic_coordinate_degree_estimate clear hn (fun p _ hp' => w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.multivariate_polynomial_criterion_23 _ _ p hp') p hp K Q h_ne_zero_368 h_mem_811

end w_arith.V.EffectiveForm_1.FiniteIndexData
