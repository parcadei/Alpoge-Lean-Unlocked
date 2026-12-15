import P.FinrankCastMono_M06141
import P.InitialTermMemWeightFiltration_M31552
import P.DefinableExistsOfReindexing_M11191

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace weight_filtration_submodule_inclusion

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem coefficient_bound_mono_1 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T' l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem weight_filtration_submodule_mono_weights {dep : ι → ℕ} {y : WittCoordinateLift p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    weight_filtration_submodule dep K y ω θ ≤ weight_filtration_submodule dep K y ω' θ :=
  fun _ hQ => mem_weight_submodule_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_submodule_iff.1 hQ a ha) (adjoint_bound_mono h a)

theorem weight_filtration_eq [Fintype ι] {dep : ι → ℕ} {y y' : WittCoordinateLift p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    weight_filtration_submodule dep K y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ = weight_filtration_submodule dep K y' (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ := by
  refine weight_filtration_congr_1 fun l hl => MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h'])

end weight_filtration_submodule_inclusion

open weight_filtration_submodule_inclusion in
theorem arithmetic_polynomial_condition_holds_10 : weight_filtration_submodule_inclusion := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [weight_filtration_eq h]
  exact weight_filtration_submodule_mono_weights (coefficient_bound_mono_1 hT)

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1

namespace monomial_evaluation_membership
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem witt_polynomial_filtration_bound [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition
        (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T) γ m (u i))
    {P : MvPolynomial σ (witt_vector_ring p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  have height_bound_prod : ∀ s : Finset σ, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ideal_morphism_transport (by push_cast; ring)
  have hc : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _
  refine (hc.mul (height_bound_prod a.support)).mono (MultivariatePolynomials_1.polynomial_filtration_monotone_2 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem transformed_monomial_mem_filtration {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : Mat_100 (fun _ : κ => n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1) ∈
      weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := fun l => by
    have h := witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (witt_polynomial_lift p (m + 1) ρ c) := fun c => by
    have h := witt_polynomial_filtration_bound zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈ weight_filtration_1 p (fun _ : κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
      (finrank_adjoin_le_card_of_galois_labels p 1 B) := by
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz hA

end monomial_evaluation_membership

theorem monomial_eval_mem : monomial_evaluation_membership := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact initial_term_mem_weight_filtration (mem_weight_filtration_of_total_degree_le hn _ h1)
  · intro B
    exact initial_term_mem_weight_filtration (monomial_evaluation_membership.transformed_monomial_mem_filtration ρ hρ hn B)

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace witt_monomial_evaluation_condition

theorem lattice_pair_list_bound {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → witt_vector_ring p} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (x₀ : BoundedLatticePairs (SevenIndexConstraint ι V))
    (l : List (BoundedLatticePairs (SevenIndexConstraint ι V)))
    (h0 : q ∈ dual_lattice_submodule_1 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ dual_lattice_submodule_1 p dep N y w) :
        q ∈ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ dual_lattice_submodule_1 p dep N y a ⊓ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem summand_degree_le_succ : ∀ t : CompatibleLevelOperators ι κ Unit s, summand_degree ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold summand_degree
  split <;> omega

theorem padic_transform_successor [Fintype ι] [Fintype κ] (i : Fin s) (y : WittCoordinateLift p (CompatibleLevelOperators ι κ Unit s) (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (valuation_test_family κ i) y) (-1) m
      (exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := witt_coordinate_difference (dep := summand_degree ι κ Unit (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1)
      (valuation_test_family κ i)
    y (.inl l : CompatibleLevelOperators ι κ Unit s) (show m < summand_degree ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := witt_coordinate_difference (dep := summand_degree ι κ Unit (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1)
      (valuation_test_family κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : CompatibleLevelOperators ι κ Unit s)
    (show m < summand_degree ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [PolynomialMaps.inl_mem_valuation_family, PolynomialMaps.indexed_mem_valuation_family, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - summand_degree ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - summand_degree ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : exists_uniform_relation_bounds (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (exists_universal_support_polynomial p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l) -
          WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) y (.inl l)) -
        (exists_universal_support_polynomial p (summand_degree ι κ Unit (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inr (.inr (.inl (i, l))))) -
          WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [exists_uniform_relation_bounds, summand_level_hypotheses, WittCoordinateLift.map, hy]
    abel
  rw [key]
  exact PolynomialMaps.witt_coefficient_condition_sub hm hc

theorem witt_operator_eval_coordinate [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → witt_vector_ring p)
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (derivation_pairing ι n s k + 1)) (l : ι) :
    witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_level_entries, summand_degree]

end witt_monomial_evaluation_condition

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open MvPolynomial NumberField translated_modular_norm

namespace integral_eval_height_bound

variable {F : Type} [Field F] [NumberField F]

theorem house_le_exp_of_height_bound {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * lie_hom_of_commutator c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : lie_hom_of_commutator c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (lie_hom_of_commutator c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (lie_hom_of_commutator c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem arithmetic_point_nat_cast (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem card_support_le_of_homogeneous {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end integral_eval_height_bound

open integral_eval_height_bound in
theorem integral_eval_height_bound_holds : integral_eval_height_bound := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨exists_weighted_homogeneous_monic_relation, hc⟩ := hS
  have blo_104 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (translated_modular_norm.integer_invariant_nonneg _)) (hc 0)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := card_support_le_of_homogeneous ρ hι hsum
  have wed_100 : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [arithmetic_point_nat_cast]
          exact mul_le_mul (house_le_exp_of_height_bound hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg blo_104 (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have exh_100 : lie_hom_of_commutator (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold lie_hom_of_commutator
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 wed_100)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have power_growth_estimate_of_le_pow : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have h_loc_20936 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 power_growth_estimate_of_le_pow
  have polynomial_bound_by_sixth_power : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul h_loc_20936 polynomial_bound_by_sixth_power, Real.log_mul n1 power_growth_estimate_of_le_pow, Real.log_pow, Real.log_pow, Real.log_exp] at exh_100
  have eight_mul_sq_le_add_three_cube : ((B : ℝ) + 2) ≠ 0 := by positivity
  have mixed_sum_le_cube : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul eight_mul_sq_le_add_three_cube mixed_sum_le_cube]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg matrix_comparison_of_local_data (sub_nonneg.2 lc), la, lb, lc]

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1

namespace frobenius_level_entries_and_common_zero

theorem pow_mul_prod_rescale {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem is_unit_nat_of_small {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : witt_vector_ring p) := by
  have : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : witt_vector_ring p).coeff 0 = (q : PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem witt_frobenius_product_identity {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : witt_vector_ring p) :
    (q : witt_vector_ring p) ^ a * (⇑(WittVector.frobenius (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)))^[m] ((q : witt_vector_ring p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem homogeneous_eval_map_eq_zero_iff {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* witt_vector_ring p) (q : ℕ) (hq : IsUnit (q : witt_vector_ring p)) (tan_101 : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → witt_vector_ring p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : witt_vector_ring p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with h_arg_1973
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with h_loc_22791
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, h_loc_22791, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), pow_mul_prod_rescale (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ tan_101)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : witt_vector_ring p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, h_loc_22791, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : witt_vector_ring p) ^ D), pow_mul_prod_rescale (q : witt_vector_ring p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem eval_cast_commutes_with_map {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end frobenius_level_entries_and_common_zero

open frobenius_level_entries_and_common_zero in
theorem integer_poly_relation : frobenius_level_entries_and_common_zero := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have tan_101 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => homogeneous_eval_map_eq_zero_iff σ q (is_unit_nat_of_small hq hpq) tan_101 y e z (ρ c)
      (hρ c) hz⟩
  rw [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_frobenius_product_identity]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [witt_level_entries, level_operator_entry_1, level_exponent]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [witt_level_entries, level_operator_entry_1, level_exponent]
    · exact hz _
    · simp only [witt_level_entries, level_operator_entry_1, level_exponent]
      split_ifs
      · exact hz m
      · simp
    · simp [witt_level_entries, level_operator_entry_1, level_exponent]
  · simp only [level_exponent, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [witt_level_entries, level_operator_entry_1, apply_ite σ, -eval_map, eval_cast_commutes_with_map]

end w_arith.AllDegreesForm_1.DifferentialHypotheses

end

end
