import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A.CompatibleLevelOperators
open Polynomial Metric Matrix
section
variable {R : Type} [CommRing R] [Algebra ℂ R] {V : Submodule ℂ R} {C : ℕ}
def Mri_100 (V : Submodule ℂ R) (C : ℕ) : Prop := 1 ∈ V ∧ ∀ k : ℕ, Module.rank ℂ ↥(V ^ k) ≤ (C * (k + 1) : ℕ)
def TupleClosureAxioms (f : R) (d : ℕ) : Submodule ℂ R := .span ℂ (Set.range fun i : Fin d => f ^ i.1)
theorem iterate_mem_ratio_closure (f : R) {d i : ℕ} (h : i < d) : f ^ i ∈ TupleClosureAxioms f d := Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
theorem endomorphism_product_single (f : R) {d : ℕ} (h : 0 < d) : 1 ∈ TupleClosureAxioms f d := by simpa using iterate_mem_ratio_closure f h
theorem rank_tuple_closure_le (f : R) (d : ℕ) : Module.rank ℂ (TupleClosureAxioms f d) ≤ d :=
  (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin d))
theorem rank_mul_le_3 (U W : Submodule ℂ R) : Module.rank ℂ ↥(U * W) ≤ Module.rank ℂ U * Module.rank ℂ W := by
  rw [← Submodule.mulMap_range, ← rank_tensorProduct']; exact rank_range_le _
theorem quadratic_tuple_filtration (s : R) : Mri_100 (TupleClosureAxioms s 2) 1 := by
  refine ⟨endomorphism_product_single s two_pos, fun k => (Submodule.rank_mono (t := TupleClosureAxioms s (k + 1)) ?_).trans (by rw [one_mul]; exact rank_tuple_closure_le s _)⟩
  induction k with
  | zero => exact (pow_zero _).trans_le (Submodule.one_le.2 (endomorphism_product_single s one_pos))
  | succ k ih =>
    refine (pow_succ _ k).trans_le ((mul_le_mul' ih le_rfl).trans ((Submodule.span_mul_span ℂ _ _).trans_le (Submodule.span_le.2 ?_)))
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (pow_add s i j).symm (iterate_mem_ratio_closure s (by omega))
theorem Mri_100.mono (h : Mri_100 V C) {C' : ℕ} (c : C ≤ C') : Mri_100 V C' :=
  ⟨h.1, fun k => (h.2 k).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ c))⟩
theorem Mri_100.exists_uniform_valuation_bound_of_is_algebraic (h : Mri_100 V C) {a b : ℕ} (c : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (Submodule.one_le.2 h.1) c
theorem Mri_100.ev (h : Mri_100 V C) {σ : Type} {y : σ → R} (m : ∀ i, y i ∈ V) {p : MvPolynomial σ ℂ} {N : ℕ} (d : p.totalDegree ≤ N) :
    MvPolynomial.aeval y p ∈ V ^ N := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun μ k => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (h.exists_uniform_valuation_bound_of_is_algebraic ((MvPolynomial.le_totalDegree k).trans d) ?_)
  rw [Finsupp.sum]
  induction μ.support using Finset.induction_on with
  | empty => exact Submodule.one_le.1 (pow_zero V).ge
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (m i) _) ih
theorem Mri_100.exists_spanning_families_of_power_bound [Nontrivial R] (h : Mri_100 V C) {f : R} {a : ℕ → R} {N d : ℕ} (m : ∀ i, a i ∈ V ^ N) (u : IsUnit (a d))
    (e : ∑ i ∈ Finset.range (d + 1), a i * f ^ i = 0) : Mri_100 (V ⊔ ℂ ∙ f) (C * (N + 1) * d) := by
  have d0 : 0 < d := Nat.pos_of_ne_zero fun z => u.ne_zero (by simpa [z] using e)
  have m' := fun i {j} (t : j < d) => Submodule.mul_mem_mul (h.exists_uniform_valuation_bound_of_is_algebraic N.le_succ (m i)) (iterate_mem_ratio_closure f t)
  have s : (ℂ ∙ a d) * (V ⊔ ℂ ∙ f) * TupleClosureAxioms f d ≤ V ^ (N + 1) * TupleClosureAxioms f d := by
    rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.span_mul_span]
    refine sup_le (mul_le_mul' ((mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 (m d)) le_rfl).trans (pow_succ V N).ge) le_rfl)
      ((Submodule.span_mul_span ℂ _ _).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨_, ⟨_, rfl, f, rfl, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (show _ = a d * f ^ (i.1 + 1) by ring) ?_
    rcases (Nat.succ_le_of_lt i.2).eq_or_lt with t | t
    · rw [show i.1 + 1 = d from t, eq_neg_of_add_eq_zero_right ((Finset.sum_range_succ _ d).symm.trans e)]
      exact neg_mem (sum_mem fun j k => m' j (Finset.mem_range.1 k))
    · exact m' d t
  refine ⟨Submodule.mem_sup_left h.1, fun k => ?_⟩
  have s' : ((ℂ ∙ a d) * (V ⊔ ℂ ∙ f)) ^ k * TupleClosureAxioms f d ≤ (V ^ (N + 1)) ^ k * TupleClosureAxioms f d := by
    generalize (ℂ ∙ a d) * (V ⊔ ℂ ∙ f) = A, V ^ (N + 1) = W at s
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul' le_rfl s).trans ((mul_left_comm _ _ _).trans_le (mul_le_mul' le_rfl ih))
  rw [mul_pow, ← pow_mul] at s'
  refine (LinearMap.rank_le_of_injective ((LinearMap.mulLeft ℂ (a d ^ k)).restrict fun x t => s' (Set.mem_of_eq_of_mem (mul_one _).symm
    (Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) k) t) (endomorphism_product_single f d0))))
    fun x y t => Subtype.ext ((u.pow k).mul_left_cancel (congrArg Subtype.val t))).trans ((rank_mul_le_3 _ _).trans
    ((mul_le_mul' (h.2 _) (rank_tuple_closure_le f d)).trans ?_))
  rw [← Nat.cast_mul, Nat.cast_le, mul_right_comm _ d, mul_assoc C (N + 1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
end

abbrev bidegree_component_1 : Set ℂ := ball 0 1
theorem algebraic_independent_of_adjoin_eq_top {h : ℂ → ℂ} (d : DifferentiableOn ℂ h bidegree_component_1) (z : ¬ ∀ s ∈ bidegree_component_1, h s = 0) {n : ℕ} {t : Fin n → ℂ} (i : Function.Injective t)
    (r : ∀ j, t j ∈ bidegree_component_1 ∧ h (t j) = 0) (m : ℕ) (c : Fin m → Fin n → ℂ)
    (e : ∀ s ∈ bidegree_component_1, ∑ b : Fin m, (∑ a : Fin n, s ^ a.1 * c b a) * h s ^ b.1 = 0) : c = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have c0 : c 0 = 0 := eq_zero_of_forall_index_sum_pow_mul_eq_zero i fun j => by
      simpa [Fin.sum_univ_succ, (r j).2] using e _ (r j).1
    refine funext (Fin.cases c0 (congrFun (ih (fun b => c b.succ) (((d.analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero
      (DifferentiableOn.analyticOnNhd (by fun_prop) isOpen_ball) (fun s k => ?_) (convex_ball _ _).isPreconnected).resolve_left z))))
    rw [← e s k, Fin.sum_univ_succ, c0, Finset.mul_sum]
    simp [pow_succ', mul_left_comm]
theorem val {V : Submodule ℂ (bidegree_component_1 → ℂ)} {C : ℕ} (h : Mri_100 V C) (hs : Subtype.val ∈ V) {G : ℂ → ℂ} (m : (fun s : bidegree_component_1 => G s) ∈ V)
    (d : DifferentiableOn ℂ G bidegree_component_1) (v : ℂ) : (∀ s ∈ bidegree_component_1, G s = v) ∨ {s ∈ bidegree_component_1 | G s = v}.encard ≤ (2 * C + 1 : ℕ) := by
  refine or_iff_not_imp_left.2 fun z => not_lt.1 fun k => ?_
  obtain ⟨t, t1, t2⟩ := (Set.finite_univ (α := Fin (2 * C + 1 + 1))).exists_injOn_of_encard_le (t := {s ∈ bidegree_component_1 | G s = v}) (by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_succ]; exact Order.add_one_le_of_lt k)
  generalize hn : 2 * C + 1 + 1 = n at t t1 t2
  have m' : ∀ p : Fin n × Fin n, Subtype.val ^ p.2.1 * ((fun s : bidegree_component_1 => G s) - v • 1) ^ p.1.1 ∈ V ^ (n + n) := fun p => by
    rw [pow_add]
    exact Submodule.mul_mem_mul (h.exists_uniform_valuation_bound_of_is_algebraic p.2.2.le (Submodule.pow_mem_pow _ hs _))
      (h.exists_uniform_valuation_bound_of_is_algebraic p.1.2.le (Submodule.pow_mem_pow _ (sub_mem m (V.smul_mem v h.1)) _))
  have := (LinearIndependent.of_comp (v := fun p => (⟨_, m' p⟩ : ↥(V ^ (n + n)))) (Submodule.subtype _) (Fintype.linearIndependent_iff.2
    fun c e p => congrFun₂ (algebraic_independent_of_adjoin_eq_top (d.sub_const v) (fun k => z fun s a => sub_eq_zero.1 (k s a)) (Set.injOn_univ.1 t2) (fun j =>
      ⟨(t1 trivial).1, sub_eq_zero.2 (t1 trivial).2⟩) n (fun b a => c (b, a)) fun s k => by
      simpa [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using congrFun e ⟨s, k⟩) p.1 p.2)).cardinal_le_rank.trans (h.2 _)
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_fin] at this
  subst hn
  nlinarith
def NondegenerateAdjointRepresentation (c : ℝ) : Prop := ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (ball 0 r) → (∀ s ∈ ball (0 : ℂ) r, g s ≠ 0) →
  (∀ v, {s ∈ ball (0 : ℂ) r | g s = v}.encard ≤ n) → r * ‖deriv g 0 / g 0‖ ≤ c * n
theorem exists_complex_lattice_realization {c : ℝ} (L : NondegenerateAdjointRepresentation c) {G : ℂ → ℂ} {n : ℕ} {ε : ℂ} (d : DifferentiableOn ℂ G bidegree_component_1) (z : ∀ s ∈ bidegree_component_1, G s ≠ 0)
    (v : ∀ v, (∀ s ∈ bidegree_component_1, G s = v) ∨ {s ∈ bidegree_component_1 | G s = v}.encard ≤ n) (k : ‖ε‖ ≤ 1 / 2) (c0 : 0 ≤ c) (k' : c * n * ‖ε‖ ≤ 1 / 10) :
    ‖G ε - G 0‖ ≤ ‖G 0‖ / 4 := by
  have s : closedBall 0 ‖ε‖ ⊆ bidegree_component_1 := closedBall_subset_ball (by linarith)
  have m0 := mem_closedBall_self (x := (0 : ℂ)) (norm_nonneg ε)
  have m1 := mem_closedBall_zero_iff.2 (le_refl ‖ε‖)
  by_cases com_109 : ∃ v, ∀ s ∈ bidegree_component_1, G s = v
  · obtain ⟨v, e⟩ := com_109
    rw [e _ (s m1), e _ (s m0), sub_self, norm_zero]; positivity
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (isCompact_closedBall 0 ‖ε‖).exists_isMaxOn ⟨0, m0⟩ (d.continuousOn.mono s).norm
  have b : ∀ y ∈ closedBall 0 ‖ε‖, ‖G y - G 0‖ ≤ ‖G u‖ / 5 := fun y m => ((convex_closedBall 0 ‖ε‖).norm_image_sub_le_of_norm_deriv_le
    (C := 2 * (c * n) * ‖G u‖) (fun x a => d.differentiableAt (isOpen_ball.mem_nhds (s a))) (fun x a => by
      have t : Set.MapsTo (· + x) (ball 0 (1 / 2)) bidegree_component_1 := fun y f => mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by
        linarith [mem_ball_zero_iff.1 f, mem_closedBall_zero_iff.1 a]))
      have := L (fun y => G (y + x)) (1 / 2) n one_half_pos (d.comp (by fun_prop) t) (fun y f => z _ (t f)) fun w =>
        (Set.encard_le_encard_of_injOn (f := (· + x)) (t := {s ∈ bidegree_component_1 | G s = w}) (fun y f => ⟨t f.1, f.2⟩) (add_left_injective x).injOn).trans
          ((v w).resolve_left fun f => com_109 ⟨w, f⟩)
      rw [deriv_comp_add_const, zero_add, norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 (z x (s a)))] at this
      have := mul_le_mul_of_nonneg_left (show ‖G x‖ ≤ ‖G u‖ from mem_subfield_of_algebraic_sequence a) (show 0 ≤ c * n by positivity)
      linarith) m0 m).trans (by
      have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 m) (show 0 ≤ c * n by positivity)).trans k')
        (norm_nonneg (G u))
      rw [sub_zero]; linarith)
  linarith [b ε m1, b u u1, norm_sub_norm_le (G u) (G 0)]

theorem exists_complementary_rank_minor {ι κ : Type} [Fintype κ] [DecidableEq κ] (a : ι → κ → ℂ) (h : ∀ z, (∀ i, a i ⬝ᵥ z = 0) → z = 0) :
    ∃ I : κ → ι, (of fun p => a (I p)).det ≠ 0 := by
  obtain ⟨κ', f, -, s, l⟩ := exists_linearIndependent' ℂ a
  have t : ⊤ ≤ Submodule.span ℂ (Set.range (a ∘ f)) := top_le_iff.2 (s.trans (by_contra fun z => by
    obtain ⟨φ, base_change_morphism, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 z)
    refine base_change_morphism ((Pi.basisFun ℂ κ).ext (congrFun (h (fun j => φ (Pi.basisFun ℂ κ j)) fun i => ?_)))
    rw [← show φ (a i) = 0 from k (Submodule.subset_span ⟨i, rfl⟩), ← congrArg φ ((Pi.basisFun ℂ κ).sum_repr (a i)), map_sum]
    simp [dotProduct]))
  let e := (Pi.basisFun ℂ κ).indexEquiv (.mk l t)
  exact ⟨f ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (l.comp e e.injective))).ne_zero⟩
def pow_100 (g : ℂ[X]) : ℂ[X] := ∏ r ∈ g.roots.toFinset, (X - C r)
section
variable {g : ℂ[X]}
theorem power_basis_different_monic : (pow_100 g).Monic := monic_prod_X_sub_C _ _
theorem nat_degree_eq_card_distinct_roots : (pow_100 g).natDegree = g.roots.toFinset.card := natDegree_finsetProd_X_sub_C_eq_card _ _
theorem derivative_ne_zero_at_root {v : ℂ} (e : (pow_100 g).eval v = 0) : (pow_100 g).derivative.eval v ≠ 0 :=
  (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id).eval₂_derivative_ne_zero (.id ℂ) e
variable (symmetric_shear_conjugation : g ≠ 0)
include symmetric_shear_conjugation
theorem eval_eq_zero_iff {v : ℂ} : (pow_100 g).eval v = 0 ↔ g.eval v = 0 := by
  simp [pow_100, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, symmetric_shear_conjugation]
variable (z : g.eval 0 = 0)
include z
theorem nat_degree_pos : 0 < g.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root symmetric_shear_conjugation z)
theorem derivative_ne_zero_1 : g.derivative ≠ 0 := fun e => (nat_degree_pos symmetric_shear_conjugation z).ne' (derivative_eq_zero.1 e)
theorem exists_derivative_multiple_lt_degree : ∃ u, pow_100 g * g.derivative = g * u ∧ u.natDegree < (pow_100 g).natDegree := by
  have n := mul_ne_zero (power_basis_different_monic (g := g)).ne_zero (derivative_ne_zero_1 symmetric_shear_conjugation z)
  obtain ⟨u, e⟩ := (IsAlgClosed.dvd_iff_roots_le_roots symmetric_shear_conjugation n).2 (Multiset.le_iff_count.2 fun r => by
    rw [count_roots, count_roots, rootMultiplicity_mul n]
    by_cases k : g.IsRoot r
    · have := (rootMultiplicity_pos power_basis_different_monic.ne_zero).2 ((eval_eq_zero_iff symmetric_shear_conjugation).2 k)
      rw [derivative_rootMultiplicity_of_root k]; omega
    · rw [rootMultiplicity_eq_zero k]; omega)
  have := congrArg natDegree e
  rw [natDegree_mul power_basis_different_monic.ne_zero (derivative_ne_zero_1 symmetric_shear_conjugation z), natDegree_mul symmetric_shear_conjugation (right_ne_zero_of_mul (e ▸ n))] at this
  exact ⟨u, e, by have := natDegree_derivative_lt (nat_degree_pos symmetric_shear_conjugation z).ne'; omega⟩
theorem eq_zero_of_derivative_relation {U W : ℂ[X]} (e : U * g + W * g.derivative = 0) (d : W.degree < (pow_100 g).natDegree) : U = 0 ∧ W = 0 := by
  obtain rfl : W = 0 := by_contra fun w => w (eq_zero_of_degree_lt_of_eval_finset_eq_zero _ (nat_degree_eq_card_distinct_roots ▸ d) fun r k => by_contra fun t => by
    have k := isRoot_of_mem_roots (Multiset.mem_toFinset.1 k)
    have n := mul_ne_zero w (derivative_ne_zero_1 symmetric_shear_conjugation z)
    have a := (le_rootMultiplicity_iff n).2 ((pow_rootMultiplicity_dvd g r).trans ⟨-U, by linear_combination e⟩)
    have := (rootMultiplicity_pos symmetric_shear_conjugation).2 k
    rw [rootMultiplicity_mul n, rootMultiplicity_eq_zero t, derivative_rootMultiplicity_of_root k] at a; omega)
  exact ⟨by simpa [symmetric_shear_conjugation] using e, rfl⟩
end
def homogeneous_gradient_estimate {A : Type} [CommRing A] (F : A[X]) (m : ℕ) (i : ℕ) : Fin m ⊕ Fin m → A :=
  Sum.elim (fun k => (X ^ k.1 * F).coeff i) fun k => (X ^ k.1 * F.derivative).coeff i
theorem dot_product_eq_coeff_mul_add_derivative (g : ℂ[X]) {m : ℕ} (i : ℕ) (u w : Fin m → ℂ) :
    homogeneous_gradient_estimate g m i ⬝ᵥ Sum.elim u w = (ofFn m u * g + ofFn m w * g.derivative).coeff i := by
  simp only [homogeneous_gradient_estimate, sumElim_dotProduct_sumElim]
  simp only [dotProduct, ofFn_eq_sum_monomial, Finset.sum_mul, coeff_add, finsetSum_coeff, ← C_mul_X_pow_eq_monomial, mul_assoc,
    coeff_C_mul, mul_comm (u _), mul_comm (w _)]
theorem of_fn_eq_sub_leading_term {w : ℂ[X]} {m : ℕ} (d : w.natDegree ≤ m) : ofFn m (fun k => w.coeff k) = w - C (w.coeff m) * X ^ m := by
  rw [eq_sub_iff_add_eq, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial, ← Finset.sum_range fun k => monomial k (w.coeff k),
    ← Finset.sum_range_succ fun k => monomial k (w.coeff k), ← as_sum_range' w _ (Nat.lt_succ_of_le d)]
abbrev ev {σ : Type} (y : σ → ℂ) := MvPolynomial.eval y
def ReductionCompatible {σ : Type} (F : (MvPolynomial σ ℂ)[X]) (D : MvPolynomial σ ℂ) (m : ℕ) : Prop := ∀ k, ∃ ω, ∀ y,
  ev y (F.leadingCoeff * D) ≠ 0 → (pow_100 (F.map (ev y))).natDegree = m ∧ ev y D * (pow_100 (F.map (ev y))).coeff k = ev y ω
theorem map_ne_zero_of_eval_leading_coeff_ne_zero {σ : Type} {F : (MvPolynomial σ ℂ)[X]} {y : σ → ℂ} (h : ev y F.leadingCoeff ≠ 0) : F.map (ev y) ≠ 0 :=
  fun z => h ((coeff_map _ _).symm.trans (by rw [z, coeff_zero]))
theorem hypersurface_bound_of_jacobian {σ : Type} {F : (MvPolynomial σ ℂ)[X]} (fixed_subfield : F ≠ 0) (z : ∀ y, (F.map (ev y)).eval 0 = 0) :
    ∃ m ≤ F.natDegree, ∃ I : Fin m ⊕ Fin m → ℕ, F.leadingCoeff * (of fun p => homogeneous_gradient_estimate F m (I p)).det ≠ 0 ∧
      ReductionCompatible F (of fun p => homogeneous_gradient_estimate F m (I p)).det m := by
  have le : ∀ y, (pow_100 (F.map (ev y))).natDegree ≤ F.natDegree := fun y => nat_degree_eq_card_distinct_roots.trans_le ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le))
  obtain ⟨y₁, h₁⟩ := not_forall.1 (mt MvPolynomial.funext (leadingCoeff_ne_zero.2 fixed_subfield))
  obtain ⟨m, ⟨y₀, h₀, hm⟩, homogeneous_relation_matrix⟩ := Set.exists_max_image ((fun y => (pow_100 (F.map (ev y))).natDegree) '' {y | ev y F.leadingCoeff ≠ 0}) id
    ((Set.finite_le_nat _).subset (Set.forall_mem_image.2 fun y _ => le y)) ⟨_, y₁, by simpa using h₁, rfl⟩
  obtain ⟨I, hI⟩ := exists_complementary_rank_minor (homogeneous_gradient_estimate (F.map (ev y₀)) m) fun u e => by
    obtain ⟨a, b⟩ := eq_zero_of_derivative_relation (map_ne_zero_of_eval_leading_coeff_ne_zero h₀) (z y₀) (Polynomial.ext fun i => (dot_product_eq_coeff_mul_add_derivative _ i (u ∘ .inl) (u ∘ .inr)).symm.trans (by
      rw [Sum.elim_comp_inl_inr]; exact e i)) (by rw [show natDegree _ = m from hm]; exact ofFn_degree_lt _)
    exact funext (Sum.rec (congrFun (injective_ofFn m (a.trans (map_zero _).symm))) (congrFun (injective_ofFn m (b.trans (map_zero _).symm))))
  have cm : ∀ y, (ev y).mapMatrix (of fun p => homogeneous_gradient_estimate F m (I p)) = of fun p => homogeneous_gradient_estimate (F.map (ev y)) m (I p) := fun y =>
    Matrix.ext fun p q => by cases q <;> simp [homogeneous_gradient_estimate, ← coeff_map, derivative_map]
  refine ⟨m, hm ▸ le y₀, I, mul_ne_zero (leadingCoeff_ne_zero.2 fixed_subfield) fun e => hI (by rw [← cm, ← RingHom.map_det, e, map_zero]), ?_⟩
  generalize (of fun p => homogeneous_gradient_estimate F m (I p)) = M at cm
  have k : ∀ y, ev y (F.leadingCoeff * M.det) ≠ 0 → (pow_100 (F.map (ev y))).natDegree = m ∧ ∀ k : Fin m,
      ev y M.det * (pow_100 (F.map (ev y))).coeff k = ev y (-(M.adjugate *ᵥ fun p => (X ^ m * F.derivative).coeff (I p)) (.inr k)) := fun y h => by
    rw [map_mul, mul_ne_zero_iff, RingHom.map_det] at h
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_derivative_multiple_lt_degree (map_ne_zero_of_eval_leading_coeff_ne_zero h.1) (z y)
    have d : (pow_100 (F.map (ev y))).natDegree ≤ m := homogeneous_relation_matrix _ ⟨y, h.1, rfl⟩
    have local_congruence_of_intertwining := power_basis_different_monic (g := F.map (ev y))
    generalize pow_100 (F.map (ev y)) = w at *
    have e : (ev y).mapMatrix M *ᵥ Sum.elim (fun k => (-u).coeff k) (fun k => w.coeff k) =
        -w.coeff m • ev y ∘ fun p => (X ^ m * F.derivative).coeff (I p) := funext fun p => by
      rw [cm]
      refine (dot_product_eq_coeff_mul_add_derivative _ _ _ _).trans ?_
      rw [of_fn_eq_sub_leading_term d, of_fn_eq_sub_leading_term (by rw [natDegree_neg]; omega), coeff_eq_zero_of_natDegree_lt (p := -u) (by rw [natDegree_neg]; omega),
        Pi.smul_apply, Function.comp_apply, ← coeff_map (ev y), smul_eq_mul, ← coeff_C_mul, Polynomial.map_mul, ← derivative_map]
      refine congrArg (coeff · (I p)) ?_
      simp only [map_zero, map_neg, Polynomial.map_pow, map_X]
      linear_combination u1
    obtain rfl : w.natDegree = m := d.antisymm (le_natDegree_of_ne_zero fun t => local_congruence_of_intertwining.ne_zero (by
      have := of_fn_eq_sub_leading_term d
      rw [t, neg_zero, zero_smul] at e
      rw [show (fun k : Fin m => w.coeff k) = 0 from funext fun k => congrFun (eq_zero_of_mulVec_eq_zero h.2 e) (.inr k), t] at this
      simpa using this.symm))
    refine ⟨rfl, fun k => ?_⟩
    have := congrFun (congrArg (((ev y).mapMatrix M).adjugate *ᵥ ·) e) (.inr k)
    simp only [mulVec_mulVec, adjugate_mul, local_congruence_of_intertwining.coeff_natDegree] at this
    rw [smul_mulVec, one_mulVec, mulVec_smul, ← RingHom.map_adjugate, ← RingHom.map_det] at this
    rw [map_neg, RingHom.map_mulVec]
    simpa using this
  intro j
  rcases lt_trichotomy j m with t | rfl | t
  · exact ⟨_, fun y h => ⟨(k y h).1, (k y h).2 ⟨j, t⟩⟩⟩
  · exact ⟨M.det, fun y h => ⟨(k y h).1, (congrArg _ ((congrArg _ (k y h).1.symm).trans power_basis_different_monic.coeff_natDegree)).trans (mul_one _)⟩⟩
  · exact ⟨0, fun y h => ⟨(k y h).1, by rw [coeff_eq_zero_of_natDegree_lt ((k y h).1.trans_lt t), mul_zero, map_zero]⟩⟩

end finite_scale_index.LT.A.CompatibleLevelOperators
