import P.SemilinearDegreeTransfer_M10167
import P.TotalDegreeAevalLeOfWeightedHomogeneou_M79885

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_relation_hypothesis_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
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
    (h : ∀ v ∈ s, f v ∈ weight_filtration_1 p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ weight_filtration_1 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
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
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (Pol_101 K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_filtration_1 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_filtration_1 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ weight_filtration_1 p dep K ω γ := by
  refine aeval_mem_weight_filtration_1 φ _ _ γ (fun v wed_100 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ wed_100)).2)).trans hj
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
    IsWeightedHomogeneous (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.weighted_homogeneous_of_recurrence p
      (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.pair_weight p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.weighted_homogeneous_renamed_witt_polynomial p 1 1 0 n
    have h1 := w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.weighted_homogeneous_renamed_witt_polynomial p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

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
  refine weighted_polynomial_coeff_mem_filtration m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := pair_weight_estimate (p := p) 1 0 a
  have e1 := pair_weight_estimate (p := p) 0 1 a
  rw [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_mul_weighted_homogeneous p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_mul_weighted_homogeneous p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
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
    weighted_support_sum_le m j a (w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1.Loc.witt_add_weighted_homogeneous p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem witt_sub_coeff_mem_filtration (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (Pol_101 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_filtration_1 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_filtration_1 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact weighted_polynomial_coeff_mem_filtration m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_support_sum_le m j a (witt_sub_weight_bound j (mem_support_iff.1 ha)) lam mu

theorem teichmuller_coeff_mem_filtration (m : ℕ) (c : Pol_101 K dep) (lam : ℝ) (hc : c ∈ weight_filtration_1 p dep K ω (lam / p ^ m))
    (j : ℕ) :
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

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

namespace weighted_filtration_membership

section augmented_atlas_filtration
variable {σ K : Type} [CommRing K]

def weighted_degree_filtration (w : σ → ℕ) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end augmented_atlas_filtration

theorem filtration_pow_mem {S : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem prod_mem_filtration_sum_1 {S τ : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ} {K : Type} [CommRing K]

theorem one_mem_weight_filtration_zero_1 (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Pol_101 K dep} (h : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prod_mem_weight_filtration_sum {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → Pol_101 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weight_filtration_1 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weight_filtration_1 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mul_mem_weight_filtration_add_2 (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem weight_eq_support_sum_1 {m : ℕ} (h_linIndep_45 : ∀ l, dep l = m + 1) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [exists_monic_division_degree_bound, h_linIndep_45, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem weight_filtration_of_coordinate_bounds {m : ℕ} (h_linIndep_45 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : WittCoordinateLift p ι (Pol_101 K h_loc_2562))
    (hx : ∀ v : RelationTerm dep, (x v.1.1).coeff v.1.2 ∈ weight_filtration_1 p h_loc_2562 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : Mat_100 dep) : ev K dep x (monomial a 1) ∈ weight_filtration_1 p h_loc_2562 K ω' (Λ * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, weight_eq_support_sum_1 h_linIndep_45, Finset.mul_sum]
  refine prod_mem_weight_filtration_sum _ _ _ fun v _ => ?_
  convert pow_mem_weight_filtration_4 (hx v) (a v) using 2
  ring

theorem witt_coefficient_weight_bound {m : ℕ} (h_linIndep_45 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : WittCoordinateLift p ι (Pol_101 K h_loc_2562))
    (hx : ∀ v : RelationTerm dep, (x v.1.1).coeff v.1.2 ∈ weight_filtration_1 p h_loc_2562 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 γ) : ev K dep x Q ∈ weight_filtration_1 p h_loc_2562 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (mem_weight_filtration_mono_2 (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (weight_filtration_of_coordinate_bounds h_linIndep_45 x hx a))

end degrees

section exists_universal_chart_overlap
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev weight_filtration_index_type_1 : Type := RelationTerm (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def weighted_polynomial_index : weight_filtration_index_type_1 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def polynomial_index_weight_3 : weight_filtration_index_type_1 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def indexed_witt_vector (j₀ : Fin 5) : WittVector p (MvPolynomial (weight_filtration_index_type_1 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def mv_polynomial_witt_vector : WittVector p (MvPolynomial (weight_filtration_index_type_1 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def witt_coordinate_pair_1 (c' : WittVector p K) (j₀ : Fin 5) : WittCoordinateLift p (Fin 2) (MvPolynomial (weight_filtration_index_type_1 m) K) :=
  ![0, WittVector.map C c' * indexed_witt_vector p K m j₀ * mv_polynomial_witt_vector p K m]

def exi_118 (r : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (w : WittVector p (Pol_101 K (block_index r m))) :
    MvPolynomial (weight_filtration_index_type_1 m) K →ₐ[K] Pol_101 K (block_index r m) :=
  aeval (Sum.elim (fun v => (witt_lift_of_constraints p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem constant_mem_weighted_space_1 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weighted_degree_filtration (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem variable_mem_weighted_filtration {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weighted_degree_filtration (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem right_exponent_eq_prime_power {w : weight_filtration_index_type_1 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (h_loc_11972 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration w) 1 m (witt_coordinate_pair_1 p K m c' j₀ l) := by
  have hc : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact constant_mem_weighted_space_1 w _
  have hr : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w) a m (indexed_witt_vector p K m j₀) := fun j hj => by
    simp only [indexed_witt_vector, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact variable_mem_weighted_filtration w _
  have hw : MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w) b m (mv_polynomial_witt_vector p K m) := fun j hj => by
    simp only [mv_polynomial_witt_vector, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_loc_11972 j]
    exact variable_mem_weighted_filtration w _
  fin_cases l
  · exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  · exact ((hc.mul hr).mul hw).ideal_morphism_transport (by rw [zero_add, hab])

end exists_universal_chart_overlap

section exi_118
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)}
  {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem witt_coefficient_bound {w' : weight_filtration_index_type_1 m → ℕ}
    (h_loc_1503 : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w') 1 m (witt_coordinate_pair_1 p K m c' j₀ l))
    (I : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1) ∈
      (weighted_degree_filtration w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_filtration_sum_1 _ _ _ _ fun v _ => filtration_pow_mem _ (h_loc_1503 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem cast_weight_eq_pow_mul {w' : weight_filtration_index_type_1 m → ℕ} (h_loc_1503 : ∀ l,
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_degree_filtration (K := K) w') 1 m (witt_coordinate_pair_1 p K m c' j₀ l))
    (I : Mat_100 (exponent_vector 2 (m + 1))) {d : weight_filtration_index_type_1 m →₀ ℕ}
    (hd : d ∈ (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = finrank_adjoin_le_card_of_galois_labels p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (witt_coefficient_bound h_loc_1503 I d hd)
  push_cast at h
  rw [h, weight_eq_support_sum_1 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end exi_118

section valuation_monomial_lt_comparison
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)}
  {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K} {j₀ : Fin 5}

def monomial_exponent_array (d : weight_filtration_index_type_1 m →₀ ℕ) : Mat_100 (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem weight_monomial_exponent (d : weight_filtration_index_type_1 m →₀ ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) = (Finsupp.weight (weighted_polynomial_index p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [weight_eq_support_sum_1 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ wed_100 => by rw [Finsupp.notMem_support_iff.1 wed_100, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [monomial_exponent_array, weighted_polynomial_index, Finset.sum_div, mul_div_assoc]

end valuation_monomial_lt_comparison

end weighted_filtration_membership

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition

end

end
