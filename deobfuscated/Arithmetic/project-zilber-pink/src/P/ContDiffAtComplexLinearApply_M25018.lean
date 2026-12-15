import Mathlib
import P.SmallRangeSequence_M45041
import P.CastAddNeNatAdd_M54529

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem commute_monic_reductions (v w : Fin 4 → ℂ) (b : GeneratedDegreeBound) : Λ.exists_monic_division_degree_bound v (Λ.exists_monic_division_degree_bound w b) = Λ.exists_monic_division_degree_bound w (Λ.exists_monic_division_degree_bound v b) := by
  have h := congrArg (fun D : Derivation ℂ GeneratedDegreeBound GeneratedDegreeBound => D b) (ExponentialPolynomials.monic_division_comp Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem homogeneous_derivative_sub_smul (v w : Fin 4 → ℂ) : Λ.exists_monic_division_degree_bound (v - w) = Λ.exists_monic_division_degree_bound v - Λ.exists_monic_division_degree_bound w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.eventually_transform_add_1, Z.division_bound_smul, neg_one_smul, sub_eq_add_neg]

theorem coordinate_derivation_apply_coordinate (i : Fin 4) : Λ.generated_algebra_coordinate_derivation i (definable_exists_coordinates i) = 2 * integer_constraint_entry i := by
  have h := ExponentialPolynomials.derivative_single_coordinate Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (ExponentialPolynomials.cast_add_ne_nat_add_2 i i)] at h
  simpa [definable_exists_coordinates] using h

theorem coordinate_derivation_constraint_entry (i : Fin 4) :
    Λ.generated_algebra_coordinate_derivation i (integer_constraint_entry i) = Polynomial.aeval (definable_exists_coordinates i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) := by
  have h := ExponentialPolynomials.derivative_single_coordinate Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => ExponentialPolynomials.cast_add_ne_nat_add_2 i i e.symm)] at h
  simpa [integer_constraint_entry] using h

theorem derivation_constraint_eq_zero (k i : Fin 4) :
    Λ.generated_algebra_coordinate_derivation k (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [coordinate_derivation_apply_coordinate, coordinate_derivation_constraint_entry]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [ExponentialPolynomials.coordinate_derivation_other_eq_zero Λ h, ExponentialPolynomials.derivation_integer_entry_other_eq_zero Λ h]
    simp

theorem constraint_square_residual_zero (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_monic_division_degree_bound v (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.generated_algebra_coordinate_derivation k) (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, derivation_constraint_eq_zero]
      simp
  exact key Finset.univ

theorem proj_mem_and_sub_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinate_subspace J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ coordinate_subspace J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (coordinate_subspace J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem periodic_lattice_map (x la : Fin 4 → ℂ) (hla : la ∈ Λ.CompatibleLieEmbedding) : Λ.exists_bounded_degree_map (x + la) = Λ.exists_bounded_degree_map x := by
  have hl : ∀ i, la i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold PeriodPairCorrespondence.exists_bounded_degree_map
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, PeriodPairCorrespondence.period_coordinate_eq_ratio, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.eval_sum_elim_eq_algebra_map_mul i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, PeriodPairCorrespondence.weierstrass_function_component, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.eval_sum_elim_eq_algebra_map_mul i) (x i) ⟨la i, hl i⟩]

theorem translated_point_vanishes (h_arg_8402 : small_range_polynomial_specialization_condition) (p : Ideal GeneratedDegreeBound) {J : Finset (Fin 4)}
    (h : IsCompl (coordinate_subspace J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.CompatibleLieEmbedding) (hz : z ∈ integral_matrix_candidates Λ p)
    (hf : admissible_complex_quadruple Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + proj h la)) b = 0 := by
  obtain ⟨_, wed_100⟩ := proj_mem_and_sub_mem h la
  set v := la - proj h la with h_arg_12360
  have hl : ∀ i, la i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [h_arg_12360]
    abel
  have hfin : admissible_complex_quadruple Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.add_mem hi (hl i)
  have hmem := h_arg_8402 l Λ p z (-v) hz (Submodule.neg_mem _ wed_100) hfin
  intro b hb
  rw [e, periodic_lattice_map Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section CMFieldProperties_1

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def cont_diff_at_complex_linear_apply (ws : List (Bool × (Fin 4 → ℂ))) (b : GeneratedDegreeBound) : GeneratedDegreeBound :=
  ws.foldl (fun acc x => Λ.exists_monic_division_degree_bound x.2 acc) b

def lie_102 (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def theta_value_entry_nonvanishing (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem complex_linear_differential (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : GeneratedDegreeBound) :
    cont_diff_at_complex_linear_apply Λ (x :: ws) b = cont_diff_at_complex_linear_apply Λ ws (Λ.exists_monic_division_degree_bound x.2 b) := rfl

theorem empty_list_action (b : GeneratedDegreeBound) : cont_diff_at_complex_linear_apply Λ [] b = b := rfl

theorem true_count_cons (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    lie_102 (x :: ws) = lie_102 ws + if x.1 then 1 else 0 := by
  unfold lie_102
  rw [List.countP_cons]

theorem iterated_transform_add (ws : List (Bool × (Fin 4 → ℂ))) (a b : GeneratedDegreeBound) :
    cont_diff_at_complex_linear_apply Λ ws (a + b) = cont_diff_at_complex_linear_apply Λ ws a + cont_diff_at_complex_linear_apply Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [complex_linear_differential, complex_linear_differential, complex_linear_differential, map_add, ih]

theorem eval_homogeneous_smul (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : GeneratedDegreeBound) :
    cont_diff_at_complex_linear_apply Λ ws (c • b) = c • cont_diff_at_complex_linear_apply Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [complex_linear_differential, complex_linear_differential, Derivation.map_smul, ih]

theorem linear_apply_zero (ws : List (Bool × (Fin 4 → ℂ))) : cont_diff_at_complex_linear_apply Λ ws 0 = 0 := by
  simpa using eval_homogeneous_smul Λ ws 0 0

theorem iterated_derivation_commute (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : GeneratedDegreeBound) :
    cont_diff_at_complex_linear_apply Λ ws (Λ.exists_monic_division_degree_bound v b) = Λ.exists_monic_division_degree_bound v (cont_diff_at_complex_linear_apply Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [complex_linear_differential, complex_linear_differential, commute_monic_reductions, ih]

variable (p : Ideal GeneratedDegreeBound) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem mul_mem_of_gap_induction (ws : List (Bool × (Fin 4 → ℂ))) (hws : theta_value_entry_nonvanishing V W ws) :
    ∀ (t : ℕ) (c b : GeneratedDegreeBound), (∀ ws', theta_value_entry_nonvanishing V W ws' → lie_102 ws' ≤ t → cont_diff_at_complex_linear_apply Λ ws' b ∈ p) →
      lie_102 ws ≤ t → cont_diff_at_complex_linear_apply Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have h_loc_573 : theta_value_entry_nonvanishing V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [true_count_cons] at hc
    rw [complex_linear_differential, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iterated_transform_add]
    refine p.add_mem ?_ ?_
    · refine ih h_loc_573 (t - if x.1 then 1 else 0) c (Λ.exists_monic_division_degree_bound x.2 b) (fun ws' wed_100 uniform_point_valuation_bound => ?_) (by omega)
      rw [← complex_linear_differential]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact wed_100 y hy
      · rw [true_count_cons]
        omega
    · rw [mul_comm]
      exact ih h_loc_573 t (Λ.exists_monic_division_degree_bound x.2 c) b hb (by omega)

def degree_filtration_ideal (t : ℕ) : Ideal GeneratedDegreeBound where
  carrier := {b | ∀ ws, theta_value_entry_nonvanishing V W ws → lie_102 ws ≤ t → cont_diff_at_complex_linear_apply Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws wed_100 hc
    rw [iterated_transform_add]
    exact p.add_mem (ha ws wed_100 hc) (hb ws wed_100 hc)
  zero_mem' := by
    intro ws _ _
    rw [linear_apply_zero]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws wed_100 hc
    exact mul_mem_of_gap_induction Λ p V W ws wed_100 _ c b hb hc

theorem iterated_apply_mem_of_weight_le {t : ℕ} {b : GeneratedDegreeBound} :
    b ∈ degree_filtration_ideal Λ p V W t ↔ ∀ ws, theta_value_entry_nonvanishing V W ws → lie_102 ws ≤ t → cont_diff_at_complex_linear_apply Λ ws b ∈ p := Iff.rfl

theorem degree_filtration_le_ideal {t : ℕ} {b : GeneratedDegreeBound} (hb : b ∈ degree_filtration_ideal Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem degree_filtration_antitone {t t' : ℕ} (h_loc_16547 : t' ≤ t) {b : GeneratedDegreeBound} (hb : b ∈ degree_filtration_ideal Λ p V W t) :
    b ∈ degree_filtration_ideal Λ p V W t' :=
  fun ws wed_100 hc => hb ws wed_100 (hc.trans h_loc_16547)

theorem stabilizer_derivation_mem_filtration {t : ℕ} {v : Fin 4 → ℂ} (wed_100 : v ∈ V) {b : GeneratedDegreeBound} (hb : b ∈ degree_filtration_ideal Λ p V W t) :
    Λ.exists_monic_division_degree_bound v b ∈ degree_filtration_ideal Λ p V W t := by
  intro ws hws hc
  rw [← complex_linear_differential Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [true_count_cons]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => wed_100⟩
  · exact hws y hy

theorem unit_derivation_mem_filtration {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : GeneratedDegreeBound} (hb : b ∈ degree_filtration_ideal Λ p V W (t + 1)) :
    Λ.exists_monic_division_degree_bound w b ∈ degree_filtration_ideal Λ p V W t := by
  intro ws hws hc
  rw [← complex_linear_differential Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [true_count_cons]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end CMFieldProperties_1

section h_arg_2620

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem derivation_mem_filtration_of_succ (p : Ideal GeneratedDegreeBound) {J : Finset (Fin 4)} (h : IsCompl (coordinate_subspace J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.adic_unit_subgroup.map (proj h)) {b : GeneratedDegreeBound}
    (hb : b ∈ degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup (t + 1)) : Λ.exists_monic_division_degree_bound x b ∈ degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, homogeneous_derivative_sub_smul, Derivation.sub_apply]
  exact Submodule.sub_mem _ (unit_derivation_mem_filtration Λ p _ _ hw hb)
    (degree_filtration_antitone Λ p _ _ (Nat.le_succ t) (stabilizer_derivation_mem_filtration Λ p _ _ (proj_mem_and_sub_mem h w).2 hb))

def GermExpressionBound (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ GeneratedDegreeBound :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.transform_generated_degree κ (weierstrass_coordinate_hom F)}

theorem exists_unit_subgroup_expansion {w : Fin 4 → ℂ} (hw : w ∈ Λ.adic_unit_subgroup) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.tez_100 + c1 • Λ.twm_100 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PeriodPairCorrespondence.tez_100, PeriodPairCorrespondence.twm_100,
    mul_comm]

theorem transform_derivation_first_succ (κ : Fin 2 → ℕ) (b : GeneratedDegreeBound) :
    Λ.exists_monic_division_degree_bound Λ.tez_100 (Λ.transform_generated_degree κ b) = Λ.transform_generated_degree ![κ 0 + 1, κ 1] b := by
  simp only [PeriodPairCorrespondence.transform_generated_degree, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem transform_derivation_second_succ (κ : Fin 2 → ℕ) (b : GeneratedDegreeBound) :
    Λ.exists_monic_division_degree_bound Λ.twm_100 (Λ.transform_generated_degree κ b) = Λ.transform_generated_degree ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.exists_monic_division_degree_bound Λ.twm_100) (Λ.exists_monic_division_degree_bound Λ.tez_100) := fun x => commute_monic_reductions Λ _ _ x
  simp only [PeriodPairCorrespondence.transform_generated_degree, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem derivation_mem_germ_bound_succ (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.adic_unit_subgroup) {b : GeneratedDegreeBound}
    (hb : b ∈ GermExpressionBound Λ F s) : Λ.exists_monic_division_degree_bound w b ∈ GermExpressionBound Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := exists_unit_subgroup_expansion Λ hw
  have hle : GermExpressionBound Λ F s ≤ (GermExpressionBound Λ F (s + 1)).comap (Λ.exists_monic_division_degree_bound (c0 • Λ.tez_100 + c1 • Λ.twm_100)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.exists_monic_division_degree_bound (c0 • Λ.tez_100 + c1 • Λ.twm_100) (Λ.transform_generated_degree κ (weierstrass_coordinate_hom F)) ∈ GermExpressionBound Λ F (s + 1)
    rw [Z.eventually_transform_add_1, Z.division_bound_smul, Z.division_bound_smul, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, transform_derivation_first_succ, transform_derivation_second_succ]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem germ_bound_le_ideal (F : MvPolynomial (Fin 4) ℂ) (p : Ideal GeneratedDegreeBound) {s N : ℕ} (hsN : s ≤ N)
    (hp : polynomial_level_ideal Λ F N ≤ p) {b : GeneratedDegreeBound} (hb : b ∈ GermExpressionBound Λ F s) : b ∈ p := by
  have : GermExpressionBound Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem iterated_derivation_germ_bound (F : MvPolynomial (Fin 4) ℂ) (p : Ideal GeneratedDegreeBound) (N : ℕ) (hp : polynomial_level_ideal Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : theta_value_entry_nonvanishing (Stab Λ p) Λ.adic_unit_subgroup ws) :
    ∀ (t s : ℕ) (b : GeneratedDegreeBound), lie_102 ws ≤ t → b ∈ GermExpressionBound Λ F s → s + t + 1 ≤ N → cont_diff_at_complex_linear_apply Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact germ_bound_le_ideal Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have h_loc_573 : theta_value_entry_nonvanishing (Stab Λ p) Λ.adic_unit_subgroup ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [true_count_cons] at hc
    rw [complex_linear_differential]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih h_loc_573 (t - 1) (s + 1) _ (by omega) (derivation_mem_germ_bound_succ Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [iterated_derivation_commute]
      exact (hx.2 hx1) _ (ih h_loc_573 t s b (by simpa using hc) hb hst)

theorem germ_mem_degree_filtration (F : MvPolynomial (Fin 4) ℂ) (p : Ideal GeneratedDegreeBound) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : polynomial_level_ideal Λ F ((r + 1) * T') ≤ p) : polynomial_level_ideal Λ F (r * T') ≤ degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [complex_linear_differential, constraint_square_residual_zero, linear_apply_zero]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine iterated_derivation_germ_bound Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem coordinate_complement_filtration_bound (p : Ideal GeneratedDegreeBound) {J : Finset (Fin 4)} (h : IsCompl (coordinate_subspace J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.adic_unit_subgroup.map (proj h)) :
    ∀ (t : ℕ) (b : GeneratedDegreeBound), k ≤ t → b ∈ degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup t →
      (⇑(Λ.exists_monic_division_degree_bound x))^[k] b ∈ degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun matrix_comparison_of_local_data => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact derivation_mem_filtration_of_succ Λ p h (hx (Nat.succ_pos k)) h1

theorem projected_filtration_iteration (p : Ideal GeneratedDegreeBound) {J : Finset (Fin 4)} (h : IsCompl (coordinate_subspace J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.adic_unit_subgroup.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : GeneratedDegreeBound), (L.map μ).sum ≤ t → b ∈ degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup t →
      (L.foldr (fun j g => (⇑(Λ.exists_monic_division_degree_bound (u j)))^[μ j] ∘ g) id) b ∈
        degree_filtration_ideal Λ p (Stab Λ p) Λ.adic_unit_subgroup (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := coordinate_complement_filtration_bound Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def weighted_order_ideal_1 {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end h_arg_2620

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

theorem polynomial_condition_of_ideal (h_arg_8402 : small_range_polynomial_specialization_condition) : weighted_order_ge_of_translated_series_ideal := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : translated_series_ideal Λ F (r * T') p J Γ p1 u γ ≤ weighted_order_ideal_1 (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, h_arg_10406⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have h_loc_24222 := germ_mem_degree_filtration Λ F p T' r hT hp hb
    have h_loc_15247 := projected_filtration_iteration Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum h_loc_24222
    have house_zero_2 := translated_point_vanishes Λ h_arg_8402 p h z la hla hz.1 (by rw [h_arg_10406]; exact (hz.2.2 γ hγ).1)
      _ (degree_filtration_le_ideal Λ p _ _ h_loc_15247)
    rw [h_arg_10406] at house_zero_2
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ))).toRingHom (iterated_partial_derivative_1 (fun j => Λ.exists_monic_division_degree_bound (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, iterated_partial_derivative_1]
    rw [house_zero_2, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end residue_matrix_condition_6.WeierstrassPolynomials_1

