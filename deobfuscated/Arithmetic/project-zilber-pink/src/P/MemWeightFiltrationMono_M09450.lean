module
public import P.RelationTermWeight_M43982
public import P.TotalDegreeAevalLeOfWeightedHomogeneou_M79885

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_relation_hypothesis_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem constant_mem_unit_weight_filtration (c : K) : (C c : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : RelationTerm dep => ω v.1.1 * exists_monic_division_degree_bound p v)).le
  · exact absurd rfl ha

theorem prod_pow_mem_weight_filtration_1 {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_filtration_1 p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ weight_filtration_1 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_mem_unit_weight_filtration (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem aeval_mem_weight_filtration_1 {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → Pol_101 K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ weight_filtration_1 p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ weight_filtration_1 p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (mem_weight_filtration_mono_2 (hP a ha) (prod_pow_mem_weight_filtration_1 _ _ _ _ fun v wed_100 => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, wed_100⟩

theorem weight_int_cast {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem weighted_polynomial_coeff_mem_filtration (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (Pol_101 K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_filtration_1 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_filtration_1 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ weight_filtration_1 p dep K ω γ := by
  refine aeval_mem_weight_filtration_1 φ _ _ γ (fun v wed_100 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ wed_100)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem pair_weight_estimate (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight p δ ε) a : ℝ) := by
  rw [weight_int_cast]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight]
  push_cast
  ring

theorem witt_sub_weight_bound (n : ℕ) :
    IsWeightedHomogeneous (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.weighted_homogeneous_of_recurrence p (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.weighted_homogeneous_renamed_witt_polynomial p 1 1 0 n
    have h1 := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.weighted_homogeneous_renamed_witt_polynomial p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem weighted_support_sum_le (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := pair_weight_estimate (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem mul_coeff_mem_weight_filtration (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (Pol_101 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_filtration_1 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_filtration_1 p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ weight_filtration_1 p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine weighted_polynomial_coeff_mem_filtration m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := pair_weight_estimate (p := p) 1 0 a
  have e1 := pair_weight_estimate (p := p) 0 1 a
  rw [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_mul_weighted_homogeneous p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_mul_weighted_homogeneous p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem witt_add_coeff_mem_filtration (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (Pol_101 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_filtration_1 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_filtration_1 p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact weighted_polynomial_coeff_mem_filtration m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_support_sum_le m j a (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_add_weighted_homogeneous p 1 j (mem_support_iff.1 ha)) lam mu

theorem witt_sub_coeff_mem_filtration (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (Pol_101 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_filtration_1 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_filtration_1 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact weighted_polynomial_coeff_mem_filtration m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_support_sum_le m j a (witt_sub_weight_bound j (mem_support_iff.1 ha)) lam mu

theorem teichmuller_coeff_mem_filtration (m : ℕ) (c : Pol_101 K dep) (lam : ℝ) (hc : c ∈ weight_filtration_1 p dep K ω (lam / p ^ m)) (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem constant_coeff_mem_weight_zero (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* Pol_101 K dep) c).coeff j ∈ weight_filtration_1 p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact constant_mem_unit_weight_filtration _

theorem variable_mem_weight_filtration_const_two (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]

theorem universal_support_coeff_mem (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (exists_universal_support_polynomial p dep K l).coeff j ∈ weight_filtration_1 p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (exists_universal_support_polynomial p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : Pol_101 K dep) := by
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine mem_weight_filtration_mono_2 (le_of_eq ?_) (variable_mem_weight_filtration_const_two _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end polynomial_relation_hypothesis_3

open polynomial_relation_hypothesis_3 in
theorem weighted_polynomial_relation : polynomial_relation_hypothesis_3 := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨mul_coeff_mem_weight_filtration m j hj x y lam mu hx hy, witt_add_coeff_mem_filtration m j hj x y lam mu hx hy,
        witt_sub_coeff_mem_filtration m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => teichmuller_coeff_mem_filtration m c lam hc j,
    fun c j => constant_coeff_mem_weight_zero c j,
    fun l hl j hj => universal_support_coeff_mem m l hl j hj⟩

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
