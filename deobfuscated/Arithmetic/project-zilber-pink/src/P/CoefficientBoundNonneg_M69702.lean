module
public import P.PolynomialExpressionBoundMapOfMonomial_M58465
public import P.LinearCombinationOfUnitDet_M16175
public import P.AevalMapSubring_M19582
public import P.ExistsBoundedIntEvalNeZero_M71008

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ}

theorem seven_component_weight_bound (m : ℕ) (l : Fin 7) : seven_component_weight (m + 1) l ≤ m + 1 := by unfold seven_component_weight; split_ifs <;> omega

theorem seven_component_filtration_eq {z : Pri_101.WittCoordinateLift (ZMod (p ^ (m + 1)))} {z' : Pri_101.WittCoordinateLift ℤ} {ω : Fin 7 →
    ℝ} {θ : ℝ}
    (h : ∀ l, ω l ≠ 0 → z l = (z' l : ZMod (p ^ (m + 1)))) :
    weight_filtration_submodule (seven_component_weight (m + 1)) K (exists_bounded_int_eval_ne_zero p K z) ω θ = weight_filtration_submodule (seven_component_weight (m + 1)) K (integer_witt_lift p K z') ω θ := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine weight_filtration_congr_1 fun l hl => witt_lift_truncate_congr ?_
  have e : ((z l).val : ℤ) ≡ z' l [ZMOD (p : ℤ) ^ (m + 1)] := by
    rw [h l hl, ZMod.val_intCast]
    exact_mod_cast Int.mod_modEq _ _
  exact e.of_dvd (pow_dvd_pow _ (seven_component_weight_bound m l))

variable (p K m N) in
def constraint_submodule_2 : SevenIndexConstraint (Pri_101.WittCoordinateLift ℤ) → Submodule K (height_parameter_space p (seven_component_weight (m + 1)) K N)
  | .t z T θ => exists_bounded_integral_polynomial p _ K N (weight_filtration_submodule _ K (integer_witt_lift p K z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N))
  | .c ω γ => exists_bounded_integral_polynomial p _ K N (weight_filtration p _ K (fun l => (ω l : ℝ)) (γ * N))

theorem eval_lift_eq (x : BoundedLatticePairs (SevenIndexConstraint (Pri_101.WittCoordinateLift ℤ))) :
    (up (ZMod (p ^ (m + 1))) x).eval (constraint_submodule_1 p K (m + 1) N) = x.eval (constraint_submodule_2 p K m N) := by
  rw [up, BoundedLatticePairs.map, BoundedLatticePairs.eval_bind_2]
  congr 1
  funext a
  cases a with
  | t z T θ =>
    simp only [BoundedLatticePairs.eval.eq_1, SevenIndexConstraint.map, constraint_submodule_1, constraint_submodule_2]
    exact congrArg (exists_bounded_integral_polynomial p _ K N) (seven_component_filtration_eq (K := K) fun _ _ => rfl)
  | c ω γ => rfl

theorem fold_constraint_mem_iff {α : Type} {f : α → Submodule K (height_parameter_space p (seven_component_weight (m +
    1)) K N)} {x₀ : BoundedLatticePairs α} {L : List (BoundedLatticePairs α)}
    {Q : Pol_101 K (seven_component_weight (m + 1))} : Q ∈ homogeneous_dehomogenization_bound p _ K N ((BoundedLatticePairs.fold_lattice_pairs x₀ L).eval f) ↔
      Q ∈ homogeneous_dehomogenization_bound p _ K N (x₀.eval f) ∧ ∀ x ∈ L, Q ∈ homogeneous_dehomogenization_bound p _ K N (x.eval f) := by
  induction L with
  | nil => simp [BoundedLatticePairs.fold_lattice_pairs]
  | cons x L ih =>
    rw [show BoundedLatticePairs.fold_lattice_pairs x₀ (x :: L) = x.sup (BoundedLatticePairs.fold_lattice_pairs x₀ L) from rfl, BoundedLatticePairs.eval.eq_2, dehomogenization_inf,
        Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

theorem subspace_distance_eq_zero_of_le {V : Type} [AddCommGroup V] [Module K V] {A B : Submodule K V} (h : A ≤
    B) : subspace_distance_3 A B = 0 := by
  rw [subspace_distance_3, sup_eq_right.2 h, sub_self]

theorem coefficient_bound_nonneg (T : Finset (Fin 7)) (l : Fin 7) : 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l :=
    by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num

theorem weight_filtration_mono_17 {y : WittCoordinateLift p (Fin 7) K} {ω ω' : Fin 7 → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    weight_filtration_submodule (seven_component_weight (m + 1)) K y ω θ ≤ weight_filtration_submodule (seven_component_weight (m + 1)) K y ω' θ := by
  intro Q hQ
  rw [eval_derivative_eq_zero] at hQ ⊢
  exact fun I hI => hQ I ((adjoint_bound_mono h I).trans hI)

theorem coefficient_bound_mono {T T' : Finset (Fin 7)} (h : T ⊆ T') (l : Fin 7) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T' l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  by_cases hl : l ∈ T
  · simp [hl, h hl]
  · simp only [hl, ↓reduceIte]; split_ifs <;> norm_num

theorem weight_filtration_congr_on {z z' : Pri_101.WittCoordinateLift (ZMod (p ^ (m +
    1)))} {T : Finset (Fin 7)} {θ : ℝ} (h : ∀ l ∈ T, z l = z' l) :
    weight_filtration_submodule (seven_component_weight (m + 1)) K (exists_bounded_int_eval_ne_zero p K z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ = weight_filtration_submodule (seven_component_weight (m +
        1)) K (exists_bounded_int_eval_ne_zero p K z') (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ := by
  refine weight_filtration_congr_1 fun l hl => ?_
  have hT : l ∈ T := by_contra fun hn => hl (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hn])
  simp only [exists_bounded_int_eval_ne_zero, integer_witt_lift, h l hT]

theorem real_weight_eq_coefficient : (fun l => (subgroup_set_condition.weyl_element_anticommutes_cartan l : ℝ)) = coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {4, 5, 6} := by
  funext l; fin_cases l <;> simp [subgroup_set_condition.weyl_element_anticommutes_cartan, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]

private theorem integral_polynomial_bound_antitone {A B : Submodule K (Pol_101 K (seven_component_weight (m + 1)))} (h : A ≤ B) :
    exists_bounded_integral_polynomial p _ K N B ≤ exists_bounded_integral_polynomial p _ K N A :=
  Submodule.dualAnnihilator_anti (Submodule.comap_mono h)

theorem constraint_submodule_le {z z' : Pri_101.WittCoordinateLift (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, z l = z' l) : constraint_submodule_1 p K (m + 1) N (.t z T' θ) ≤ constraint_submodule_1 p K (m + 1) N (.t z' T θ) := by
  refine integral_polynomial_bound_antitone ?_
  rw [← weight_filtration_congr_on h]
  exact weight_filtration_mono_17 (coefficient_bound_mono hT)

theorem constraint_submodule_le_sup {z z' : Pri_101.WittCoordinateLift (ZMod (p ^ (m +
    1)))} {T T' : Finset (Fin 7)} {θ θ' : ℝ} (hT : T ⊆ T')
    (h : ∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) :
    constraint_submodule_1 p K (m + 1) N (.t z T' θ') ≤ constraint_submodule_1 p K (m + 1) N (.t z' T (θ' + θ)) ⊔ constraint_submodule_1 p K (m +
            1) N (.c subgroup_set_condition.weyl_element_anticommutes_cartan θ) := by
  set S := T.filter fun l : Fin 7 => (l : ℕ) < 4
  have hS : ∀ l ∈ S, z' l = z l := fun l hl => ((Finset.mem_filter.1 hl).elim (h l)).symm
  have hw : ∀ l, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero S l + (subgroup_set_condition.weyl_element_anticommutes_cartan l : ℝ) := by
    intro l
    rw [congrFun real_weight_eq_coefficient l]
    unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
    split_ifs with h1 h2 h3 <;> try norm_num
    exact h2 (Finset.mem_filter.2 ⟨h1, by fin_cases l <;> simp_all⟩)
  rw [dehomogenization_bound_antitone]
  simp only [constraint_submodule_1, dehomogenization_inf, polynomial_submodule_eq_inf]
  rintro Q ⟨⟨h1, hO⟩, h2, -⟩
  refine ⟨?_, hO⟩
  rw [add_mul] at h1
  have h3 := mem_weight_filtration_submodule (fun l => NNReal.coe_nonneg _) hw h1 h2
  rw [weight_filtration_congr_on hS] at h3
  exact weight_filtration_mono_17 (coefficient_bound_mono ((Finset.filter_subset _ _).trans hT)) h3

theorem mem_grid_of_bounds {d B : ℕ} {ω : Fin d → ℤ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ B) : ω ∈ eq_zero_of_grid_vanishing d B := by
  simp only [eq_zero_of_grid_vanishing, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun i => ⟨(ω i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩
  simp [Int.toNat_of_nonneg (h i).1]

private theorem map_sig {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (e : ℕ) (z : Fin 3 → A)
    (l : Fin 7) : f (sig v e z l) = sig v e (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [sig]

private theorem map_pair_coordinate_lift {A B : Type} [CommRing A] [CommRing B] (f : A →+*
    B) (v : Fin 3) (z : Fin 2 → A)
    (l : Fin 7) : f (pair_coordinate_lift v z l) = pair_coordinate_lift v (fun i => f (z i)) l := by
  fin_cases v <;> fin_cases l <;> simp [pair_coordinate_lift]

theorem eval_sig_variables (v : Fin 3) (e : ℕ) (ω : Fin 3 → ℤ) :
    (fun l => eval ω (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l)) = sig v e ω := by
  funext l
  rw [map_sig (eval ω)]
  simp

theorem eval_pair_coordinate_lift (v : Fin 3) (ω : Fin 2 → ℤ) :
    (fun l => eval ω (pair_coordinate_lift v (X : Fin 2 → MvPolynomial (Fin 2) ℤ) l)) = pair_coordinate_lift v ω := by
  funext l
  rw [map_pair_coordinate_lift (eval ω)]
  simp

theorem total_degree_sig_le (v : Fin 3) (e : ℕ) (l : Fin 7) :
    (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) l).totalDegree ≤ e + 1 := by
  have hm : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2).totalDegree ≤ e + 1 :=
    (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by simp)) (by simp))
  have hs : ((X 1 : MvPolynomial (Fin 3) ℤ) ^ e * X 2 - X 0).totalDegree ≤ e + 1 :=
    (totalDegree_sub _ _).trans (max_le hm (by simp))
  fin_cases v <;> fin_cases l <;> simp [sig] <;> first | exact hm | exact hs

theorem total_degree_pair_coordinate_le (v : Fin 3) (l : Fin 7) : (pair_coordinate_lift v (X : Fin 2 →
    MvPolynomial (Fin 2) ℤ) l).totalDegree ≤ 1 := by
  fin_cases v <;> fin_cases l <;> simp [pair_coordinate_lift]
  exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))

theorem sig_int_cast {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → ℤ) (l : Fin 7) :
    sig v e (fun i => (z i : A)) l = (sig v e z l : ℤ) := by
  simpa using (map_sig (Int.castRingHom A) v e z l).symm

theorem pair_coordinate_int_cast {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → ℤ) (l : Fin 7) :
    pair_coordinate_lift v (fun i => (z i : A)) l = (pair_coordinate_lift v z l : ℤ) := by
  simpa using (map_pair_coordinate_lift (Int.castRingHom A) v z l).symm

theorem projective_weight_le_filtration : uniform_projective_property p (seven_component_weight (m + 1)) K N ≤ weight_filtration_1 p _ K 1 N :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_weighted_submodule_iff_support.1 hQ a ha).le

theorem adjoin_finrank_product_bound (a b : ℝ) (x : Mat_100 (exponent_vector 2 (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p ![a, b] x = a * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) x + b * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {1}) x := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero] <;> ring

theorem integer_witt_lift_zero : integer_witt_lift p K (0 : Fin 7 → ℤ) = 0 := by
  funext l
  simp [integer_witt_lift]

end Ari_102.Pri_101.PolynomialElimination_2
