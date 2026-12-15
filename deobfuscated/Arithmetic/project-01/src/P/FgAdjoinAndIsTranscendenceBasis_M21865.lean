import P.IsHypersurfacePresentation_M70067
import Mathlib.Combinatorics.Nullstellensatz
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.C.ArithmeticCoordinates_1
open MvPolynomial Matrix Height
open E291425 (base_field CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1 translated_modular_norm affine_height_embedding_1)
open Fintype (card)
open AlgebraicCoordinates_1 (number_field_finrank_pos)
variable {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℝ} {k m n e : ℕ} {a b : base_field} {A : is_polynomial_map 2} {y : number_field_coordinates 2}

theorem lift (x : ι → base_field) : ∃ (K : translated_modular_norm) (y : ι → K.F), x = fun i => (y i : base_field) := ⟨.gen x, fun i => ⟨_, translated_modular_norm.coordinate_mem_generated_field x i⟩, rfl⟩
theorem exists_bivariate_lift_of_coeff_mem (a b : base_field) : ∃ (K : translated_modular_norm) (x y : K.F), a = x ∧ b = y :=
  ⟨.gen ![a, b], ⟨_, translated_modular_norm.coordinate_mem_generated_field _ 0⟩, ⟨_, translated_modular_norm.coordinate_mem_generated_field _ 1⟩, rfl, rfl⟩
theorem ad_action_eq_commutator (K : translated_modular_norm) (x : K.F) : affineHeight_1 ![1, (x : base_field)] = logHeight₁ x / Module.finrank ℚ K.F := by
  rw [show ![1, (x : base_field)] = fun i => ((![1, x] i : K.F) : base_field) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), affine_height_embedding_1,
    logHeight_swap, logHeight₁_eq_logHeight]
def S (H : ℝ) (n : ℕ) (a : base_field) : Prop := affineHeight_1 ![1, a] ≤ n * H
theorem S.mono (h : 1 ≤ H) (p : S H m a) (l : m ≤ n) : S H n a :=
  le_trans p (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans h))
theorem S.mul (p : S H m a) (q : S H n b) : S H (m + n) (a * b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := exists_bivariate_lift_of_coeff_mem a b
  have := div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (number_field_finrank_pos K.F).le
  rw [add_div, ← ad_action_eq_commutator, ← ad_action_eq_commutator, ← ad_action_eq_commutator] at this
  rw [S, Nat.cast_add, add_mul]
  exact this.trans (add_le_add p q)
theorem S.add (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a + b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := exists_bivariate_lift_of_coeff_mem a b
  have := div_le_div_of_nonneg_right (logHeight₁_add_le x y) (number_field_finrank_pos K.F).le
  rw [add_div, add_div, ← ad_action_eq_commutator, ← ad_action_eq_commutator, ← ad_action_eq_commutator, NumberField.totalWeight_eq_finrank, mul_div_cancel_left₀ _ (number_field_finrank_pos K.F).ne'] at this
  rw [S] at p q
  refine this.trans ?_
  push_cast
  linarith [Real.log_two_lt_d9]
theorem S.exi_106 (p : S H m a) : S H m (-a) := by
  obtain ⟨K, x, -, rfl, -⟩ := exists_bivariate_lift_of_coeff_mem a 0
  have := ad_action_eq_commutator K (-x)
  rw [logHeight₁_neg, ← ad_action_eq_commutator] at this
  exact this.trans_le p
theorem S.fg_adjoin_and_is_transcendence_basis (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a - b) := sub_eq_add_neg a b ▸ p.add h q.exi_106
theorem S.tendsto_of_flat_valuation_transfer : S H 0 1 := (ad_action_eq_commutator (.gen ![0]) 1).trans_le (by simp)
theorem S.exists_bounded_local_ideal_expansion : S H 0 0 := (ad_action_eq_commutator (.gen ![0]) 0).trans_le (by simp)
theorem S.pow (p : S H m a) (k : ℕ) : S H (k * m) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact .tendsto_of_flat_valuation_transfer
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul p
theorem S.linear_differential_operator_identity (h : 1 ≤ H) (n : ℕ) : S H n n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .exists_bounded_local_ideal_expansion
  | succ n ih => rw [Nat.cast_succ]; exact ih.add h .tendsto_of_flat_valuation_transfer
theorem S.pol_100 (h : 1 ≤ H) {τ : Type} {s : Finset τ} {x : τ → base_field} (p : ∀ i ∈ s, S H m (x i)) :
    S H (s.card * (m + 1)) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact S.exists_bounded_local_ideal_expansion.mono h (Nat.zero_le _)
  | cons i s z ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((p i (Finset.mem_cons_self _ _)).add h (ih fun j u => p j (Finset.mem_cons_of_mem u))).mono h (le_of_eq (by ring))
theorem S.compare_compatible_matrix_images (p : ∀ i, S H m (y i)) (α : Fin 3 → ℕ) : S H ((∑ i, α i) * m) (∏ i, y i ^ α i) := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three, add_mul, add_mul]
  exact (((p 0).pow _).mul ((p 1).pow _)).mul ((p 2).pow _)
theorem ultrametric_theta_torsion_criterion (d : A.totalDegree ≤ e) : A.support.card ≤ (e + 1) ^ 3 :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun α i => α i)
    (fun _ z => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i z).trans ((degreeOf_le_totalDegree _ _).trans d)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem sum_exponents_le_total_degree {α} (z : α ∈ A.support) : ∑ i, α i ≤ A.totalDegree :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans_le (le_totalDegree z)
theorem S.ev (h : 1 ≤ H) (d : A.totalDegree ≤ e) (c : ∀ α ∈ A.support, S H k (A.coeff α)) (p : ∀ i, S H m (y i)) :
    S H ((e + 1) ^ 3 * (k + e * m + 1)) (eval y A) := by
  rw [eval_eq']
  exact (S.pol_100 h fun α z => ((c α z).mul (S.compare_compatible_matrix_images p α)).mono h
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((sum_exponents_le_total_degree z).trans d)) _)).mono h (Nat.mul_le_mul_right _ (ultrametric_theta_torsion_criterion d))
theorem exi_110 {x : ι → base_field} (p : ∀ i, S H m (x i)) : affineHeight_1 x ≤ card ι * (m * H) := by
  classical
  obtain ⟨K, y, rfl⟩ := lift x
  have u : logHeight y ≤ ∑ s, logHeight ![1, y s] := by
    rw [← logHeight_fun_prod_eq (K := K.F) (α := ι) (ι := fun _ => Fin 2) (x := fun s => ![1, y s]) fun _ e =>
      one_ne_zero (congrFun e 0)]
    refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) (logHeight_comp_le (fun k => Pi.single k 1) _)
    rw [Function.comp_apply, Finset.prod_eq_single k (fun s _ z => by simp [z]) (by simp)]
    simp
  rw [affine_height_embedding_1]
  refine (div_le_div_of_nonneg_right u (number_field_finrank_pos _).le).trans ?_
  rw [Finset.sum_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, ← ad_action_eq_commutator]
  exact p s
theorem fg_adjoin_and_is_transcendence_basis (x : ι → base_field) (f : κ → ι) : affineHeight_1 (x ∘ f) ≤ affineHeight_1 x := by
  obtain ⟨K, y, rfl⟩ := lift x
  exact ((affine_height_embedding_1 K (y ∘ f)).trans_le (div_le_div_of_nonneg_right (logHeight_comp_le f y) (number_field_finrank_pos _).le)).trans_eq (affine_height_embedding_1 K y).symm
theorem exists_kernel_vector_bounded_affine_height (R : ι → κ → base_field) {J : ℝ} (complex_block_matrix : 0 ≤ J) (r : ∀ i, affineHeight_1 (R i) ≤ J) {v : κ → base_field} {o : κ} (n : v o ≠ 0)
    (z : ∀ i, R i ⬝ᵥ v = 0) : ∃ w : κ → base_field, w o ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ affineHeight_1 w ≤ card κ * J + card κ ^ 2 := by
  obtain ⟨K, R, v, rfl, rfl⟩ : ∃ (K : translated_modular_norm) (R' : ι → κ → K.F) (v' : κ → K.F),
      (R = fun i k => (R' i k : base_field)) ∧ v = fun k => (v' k : base_field) :=
    ⟨.gen (Sum.elim (fun a : ι × κ => R a.1 a.2) v), fun i k => ⟨_, translated_modular_norm.coordinate_mem_generated_field _ (.inl (i, k))⟩,
      fun k => ⟨_, translated_modular_norm.coordinate_mem_generated_field _ (.inr k)⟩, rfl, rfl⟩
  have c : ∀ i (w : κ → K.F), ((fun k => (R i k : base_field)) ⬝ᵥ fun k => (w k : base_field)) = (R i ⬝ᵥ w : K.F) := fun i w =>
    ((algebraMap K.F base_field).map_dotProduct _ _).symm
  obtain ⟨w, a, b, d⟩ := AlgebraicCoordinates_1.small R complex_block_matrix (fun i => (affine_height_embedding_1 K _).symm.trans_le (r i)) (.proj o : (κ → K.F) →ₗ[K.F] K.F)
    ⟨v, fun e => n (congrArg Subtype.val e), fun i => Subtype.ext ((c i v).symm.trans (z i))⟩
  exact ⟨_, fun e => a (Subtype.ext e), fun i => (c i w).trans (congrArg _ (b i)), (affine_height_embedding_1 K w).trans_le d⟩
theorem exists_normalized_relation (h : 1 ≤ H) (A : κ → is_polynomial_map 2) (d : ∀ s, (A s).totalDegree ≤ e)
    (p : ∀ y : number_field_coordinates 2, (∀ i, S H e (y i)) → ∀ s, S H m (eval y (A s))) {v : κ → base_field} {o : κ} (n : v o ≠ 0)
    (z : ∑ s, v s • A s = 0) : ∃ w : κ → base_field, w o ≠ 0 ∧ ∑ s, w s • A s = 0 ∧ affineHeight_1 w ≤ (card κ ^ 2 * (m + 1) : ℕ) * H := by
  classical
  have c : ∀ (y : number_field_coordinates 2) (w : κ → base_field), (fun s => eval y (A s)) ⬝ᵥ w = eval y (∑ s, w s • A s) := fun y w => by
    simp [dotProduct, smul_eval, mul_comm]
  obtain ⟨w, a, b, u⟩ := exists_kernel_vector_bounded_affine_height (fun (y : Fin 3 → Fin (e + 1)) s => eval (fun i => ((y i : ℕ) : base_field)) (A s))
    (J := card κ * (m * H)) (by positivity) (fun y => exi_110 (p _ fun i => (S.linear_differential_operator_identity h _).mono h (y i).is_le)) n fun y => by rw [c, z, map_zero]
  refine ⟨w, a, eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (e + 1)).image Nat.cast) (fun i => ?_) fun x hx => ?_,
    u.trans ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans
      (totalDegree_finsetSum_le fun s _ => (totalDegree_smul_le _ _).trans (d s)))
  · choose y mixed_anticommutator_eq_scaled_delta y2 using fun i => Finset.mem_image.1 (hx i)
    rw [← c, ← show (fun i => (y i : base_field)) = x from funext y2]
    exact b fun i => ⟨y i, Finset.mem_range.1 (mixed_anticommutator_eq_scaled_delta i)⟩
  · push_cast
    linarith [mul_nonneg (sq_nonneg (card κ : ℝ)) (sub_nonneg.2 h)]
theorem prime_degree_bounds_map_cast_int_matrix (h : 1 ≤ H) (g : MonomialPhaseOperator 2) (G : CommonFormallyEtaleHypersurfaceChart A) (hk : 2 * A.totalDegree * g.d ≤ k) (he : g.d * (2 * k) = e)
    (p : ∀ y : number_field_coordinates 2, (∀ i, S H e (y i)) → S H m (eval y A) ∧ ∀ i, S H m (g.cont_diff_at_complex_linear_apply y i)) : ∃ V, LevelFieldConditions (2 * k) V ∧
      corrected_block_apply V ≤ (((k + 1) * (k + 1) + (e + 1) ^ 3) ^ 2 * (2 * k * m + (m + e * e) + 1) : ℕ) * H ∧ A ∣ g.pull V := by
  classical
  obtain ⟨ν, denominator_ne_zero_and_spec, h_loc_23940⟩ : ∃ ν : Fin (k + 1) × Fin (k + 1) → Fin 3 →₀ ℕ, ν.Injective ∧ ∀ u, ∑ i, ν u i = 2 * k :=
    ⟨fun u => Finsupp.equivFunOnFinite.symm ![u.1, u.2, 2 * k - u.1 - u.2],
      fun u u' z => Prod.ext (Fin.ext (DFunLike.congr_fun z 0)) (Fin.ext (DFunLike.congr_fun z 1)), fun u => by
        have := u.1.2
        have := u.2.2
        rw [Fin.sum_univ_three]
        show (u.1 + u.2 + (2 * k - u.1 - u.2) : ℕ) = _
        omega⟩
  have hm : ∀ u, (monomial (ν u) (1 : base_field)).IsHomogeneous (2 * k) := fun u =>
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (h_loc_23940 u))
  have cf : ∀ (c : _ → base_field) u, (∑ u, c u • monomial (ν u) (1 : base_field)).coeff (ν u) = c u := fun c u => by
    simp [coeff_sum, coeff_monomial, denominator_ne_zero_and_spec.eq_iff]
  have exists_valuation_comparison_family := fun (c : _ → base_field) u (n : c u ≠ 0) => CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (A := ∑ u, c u • monomial (ν u) (1 : base_field))
    (.sum _ _ _ fun u _ => (homogeneousSubmodule _ base_field _).smul_mem _ (hm u)) fun z => n (by rw [← cf c u, z]; simp)
  have pl : ∀ c : _ → base_field, ∑ u, c u • g.pull (monomial (ν u) 1) = g.pull (∑ u, c u • monomial (ν u) 1) := fun c => by
    simp only [map_sum, map_smul]
  have ev : ∀ (y : number_field_coordinates 2) α, eval y (monomial α 1) = ∏ i, y i ^ α i := fun y α => by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  obtain ⟨c, c0, Q, q⟩ := E291425.exists_dvd_linear_combination G _ _ (fun u => g.is_homogeneous_pull (hm u)) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right k hk, Nat.mul_le_mul_left A.totalDegree g.d_pos])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 c0
  have F := g.singular_etale_pull_degree (exists_valuation_comparison_family c o ho).1
  rw [(exists_valuation_comparison_family c o ho).2, ← pl, q, he] at F
  have dq := (totalDegree_mul_of_isDomain G.1 (right_ne_zero_of_mul F.1.1)).symm.trans F.2
  obtain ⟨w, wei_121, tez_100, twm_100⟩ := exists_normalized_relation h (Sum.elim (fun u => g.pull (monomial (ν u) 1)) fun α : Q.support => A * monomial α.1 1)
    (e := e) (m := 2 * k * m + (m + e * e)) (Sum.forall.2 ⟨fun u => he ▸ (g.is_homogeneous_pull (hm u)).totalDegree_le, fun α =>
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left ((totalDegree_monomial_le _ _).trans (le_totalDegree α.2)) _).trans dq.le)⟩)
    (fun y s => Sum.forall.2 ⟨fun u => by
      rw [Sum.elim_inl, show eval y _ = eval (g.cont_diff_at_complex_linear_apply y) _ from g.aeval_pull y _, ev]
      exact (S.compare_compatible_matrix_images (p y s).2 _).mono h (h_loc_23940 u ▸ Nat.le_add_right _ _), fun α => by
      rw [Sum.elim_inr, map_mul, ev]
      exact ((p y s).1.mul (S.compare_compatible_matrix_images s _)).mono h ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ((sum_exponents_le_total_degree α.2).trans (by omega))) _).trans
        (Nat.le_add_left _ _))⟩)
    (v := Sum.elim c fun α => -Q.coeff α.1) (o := .inl o) ho (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, q, neg_smul, ← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort Q.support fun α => monomial α (Q.coeff α), support_sum_monomial_coeff, mul_neg, add_neg_cancel])
  refine ⟨_, ⟨(exists_valuation_comparison_family (w ∘ .inl) o wei_121).1, (exists_valuation_comparison_family _ o wei_121).2.le⟩, le_trans ?_ (twm_100.trans ?_), ?_⟩
  · have : ∀ α : (∑ u, (w ∘ .inl) u • monomial (ν u) (1 : base_field)).support, ∃ u, ν u = α := fun α => by_contra fun z =>
      mem_support_iff.1 α.2 (by simp [coeff_sum, coeff_monomial, not_exists.1 z])
    choose u hu using this
    exact le_of_eq_of_le (congrArg affineHeight_1 (funext fun α => by rw [← hu α, cf]; rfl)) (fg_adjoin_and_is_transcendence_basis w (.inl ∘ u))
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := ultrametric_theta_torsion_criterion (A := Q) (e := e) (by omega)
    gcongr
  · rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg] at tez_100
    rw [← pl]
    exact (dvd_neg.2 (Finset.dvd_sum fun α _ => by rw [smul_eq_C_mul]; exact (dvd_mul_right _ _).mul_left _)).trans tez_100.symm.dvd
variable {f : MonomialPhaseOperator 2}
theorem valuation_le_aeval_pow (s : WeightedIrreducibilityBounds f H) (m0 : 0 < m) (p : ∀ i, S H m (y i)) (r : ℕ) :
    ∀ i, S H (((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m) (f.cont_diff_at_complex_linear_apply^[r] y i) := by
  induction r with
  | zero => rwa [pow_zero, one_mul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, mul_assoc]
    have : 0 < ((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m := by positivity
    exact fun i => (S.ev (k := 1) s.2.1 (f.hom i).totalDegree_le (fun α _ => (s.2.2.2 i α).trans_eq (by simp)) ih).mono s.2.1
      (Nat.mul_le_mul_left _ (by nlinarith))
theorem eval_complexity_bound (s : WeightedIrreducibilityBounds f H) (p : ∀ i, S H m (y i)) : S H (18 * ((f.d + 1) ^ 3 * (f.d + 2 + f.d * m + 1)) + 5) (eval y f.exists_section_derivative_matrix) := by
  have h := s.2.1
  have u : ∀ i j, S H _ (eval y (pderiv j (f.F i))) := fun i j =>
    have d := ((f.hom i).pderiv (i := j)).totalDegree_le.trans (Nat.sub_le _ _)
    S.ev (k := f.d + 2) h d (fun α z => by
      have := (monomial_le_degreeOf j z).trans ((degreeOf_le_totalDegree _ _).trans d)
      rw [coeff_pderiv]
      exact (S.mul (m := 1) ((s.2.2.2 i _).trans_eq (by simp)) ((S.linear_differential_operator_identity h _).add h .tendsto_of_flat_valuation_transfer)).mono h (by omega)) p
  have t := fun i j k => ((u 0 i).mul (u 1 j)).mul (u 2 k)
  rw [E291425.DifferentialLieComparison.exists_section_derivative_matrix, det_fin_three]
  simp only [map_add, map_sub, map_mul, of_apply]
  exact ((((((t 0 1 2).fg_adjoin_and_is_transcendence_basis h (t 0 2 1)).fg_adjoin_and_is_transcendence_basis h (t 1 0 2)).add h (t 1 2 0)).add h (t 2 0 1)).fg_adjoin_and_is_transcendence_basis h (t 2 1 0)).mono h (by omega)
theorem exists_bounded_divisible_pullback (s : WeightedIrreducibilityBounds f H) {L r : ℕ} (l : r ≤ L) : ∃ V, LevelFieldConditions (T 5 (L + f.d)) V ∧ corrected_block_apply V ≤ (T 32 (L + f.d) : ℕ) * H ∧
    f.exists_section_derivative_matrix ∣ (f.pow r).pull V := by
  have J := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous f.section_derivative_matrix_homogeneous f.section_derivative_matrix_ne_zero
  have d0 := f.d_pos
  obtain ⟨V, a, b, c⟩ := prime_degree_bounds_map_cast_int_matrix s.2.1 (f.pow r) J.1 (k := 6 * f.d * f.d ^ r) (by
    rw [J.2, f.iterate_degree]; exact Nat.mul_le_mul_right _ (by omega)) (congrArg (· * _) (f.iterate_degree r)) fun y p =>
      ⟨(eval_complexity_bound s p).mono s.2.1 (Nat.le_add_right _ _), fun i => by
        rw [f.pow_apply_eq_iterate_1]; exact (valuation_le_aeval_pow s (by positivity) p r i).mono s.2.1 (Nat.le_add_left _ _)⟩
  have hr : r ≤ T 0 (L + f.d) := exists_alg_hom_of_relations 0
  have hd : f.d ≤ T 0 (L + f.d) := exists_alg_hom_of_relations 0
  refine ⟨V, ⟨a.1, a.2.trans (flat_local_transfer_1 5 0 ?_)⟩,
    b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (flat_local_transfer_1 30 0 ?_)) (zero_le_one.trans s.2.1)), c⟩
  all_goals
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow

end ArithmeticPolynomials_5.C.ArithmeticCoordinates_1
