module
public import P.PolynomialSizeBounds_M02302
public import P.WittEvaluationSubmoduleLaws_M67324
public import P.PolynomialParametrizationConditionHold_M24940

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_condition_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section projective_valuation_matrix_condition
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_eval_nested (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (eval_nested_mv_polynomial c x) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [eval_nested_mv_polynomial]
  · intro i; cases i <;> simp [eval_nested_mv_polynomial]

theorem map_eval_nested_mv_polynomial (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_eval_nested]; rfl

theorem derivation_eval_nested_polynomial (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [eval_polynomial_mv_polynomial, Polynomial.hom_eval₂, comp_eval_nested]

theorem solution_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : graded_configuration_bound I c) : graded_configuration_bound I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem presentation_map {Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : DifferentialGenericPoint 𝓜 c T Θ v) :
    DifferentialGenericPoint 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_eval_nested_mv_polynomial]; exact h1.map φ, by rw [← derivation_eval_nested_polynomial, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_eval_nested_mv_polynomial, ← derivation_eval_nested_polynomial, ← map_mul, h3 f]

theorem graded_polynomial_evaluation_bound {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (log_height_add_le_of_finrank_le : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have bounded_field_representation_one : (1 : R) ∈ V 0 := by simpa using hint 1
  have ten_101 : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using bounded_field_representation_one
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have height_bound_prod : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using bounded_field_representation_one
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (ten_101 _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine log_height_add_le_of_finrank_le _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (height_bound_prod d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end projective_valuation_matrix_condition

section polynomial_direction_condition_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem boa_100 {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : SeparatingFormFamily.bounded_adjoin_representation p K n y c w) (hc : c ≤ c') : SeparatingFormFamily.bounded_adjoin_representation p K n y c' w := by
  intro j hj
  refine SeparatingFormFamily.witt_evaluation_submodule_mono p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem adjoin_evaluation_degree_bound (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n y 1 (c i))
    (hx : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : SeparatingFormFamily.bounded_adjoin_representation p K n y d (eval_nested_mv_polynomial c x f) := by
  obtain ⟨-, -, -, -, hint, h_arg_469, h_arg_8949, -⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p K n η S y
  have h := graded_polynomial_evaluation_bound (fun e : ℕ => {w | SeparatingFormFamily.bounded_adjoin_representation p K n y e w})
    (fun a b hab w hw => boa_100 hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (h_arg_469 e a b ha hb).1) (fun e e' a b ha hb => h_arg_8949 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact boa_100 h hf

theorem bounded_adjoin_representation_sum (y : η → WittVector p S) {ι : Type} (t : Finset ι) (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, SeparatingFormFamily.bounded_adjoin_representation p K n y c (f i)) : SeparatingFormFamily.bounded_adjoin_representation p K n y c (∑ i ∈ t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, h_arg_469, -⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using boa_100 (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h_arg_469 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem bounded_adjoin_polynomial_specialization (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n y 1 (c i))
    (hx : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g : ℕ}
    (ha : height_polynomial_bound g a) {Θ : WittVector p S} {e : ℕ} (hΘ : SeparatingFormFamily.bounded_adjoin_representation p K n y e Θ) :
    SeparatingFormFamily.bounded_adjoin_representation p K n y ((g + g * e : ℕ) : ℝ) (eval_polynomial_mv_polynomial c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, h_arg_8949, -⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p K n η S y
  have ten_101 : ∀ k : ℕ, SeparatingFormFamily.bounded_adjoin_representation p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := h_arg_8949 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : eval_polynomial_mv_polynomial c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1), eval_nested_mv_polynomial c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine bounded_adjoin_representation_sum y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := h_arg_8949 _ _ _ _ (adjoin_evaluation_degree_bound y c x hc hx _ (ha.2 k).1) (ten_101 k)
  refine boa_100 h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem bounded_adjoin_teichmuller_const {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : SeparatingFormFamily.bounded_adjoin_representation p K n y c w) : SeparatingFormFamily.bounded_adjoin_representation p K n y c (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem witt_map_adjoin_representation (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    SeparatingFormFamily.bounded_adjoin_representation p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine SeparatingFormFamily.witt_evaluation_submodule_mono p K n y ?_ (SeparatingFormFamily.algebra_map_mem_witt_evaluation p K n y _)
  positivity

end polynomial_direction_condition_1

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def proper_of_geometric_fiber_stalks (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : WittCoordinateLift p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → Pol_101 K (fun _ : Fin s => n), (∀ j, A j ∈ weight_filtration_1 p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : WittCoordinateLift p (Fin s) S} {θ : S} {N : ℕ}

theorem constant_mem_unit_weight_filtration [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 r := by
  classical
  refine mem_iff_support_weight_le.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [finrank_adjoin_le_card_of_galois_labels] using hr
  · exact absurd rfl hd

theorem reduced_period_matrix_monotone [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ proper_of_geometric_fiber_stalks K n T θ N r) :
    z ∈ proper_of_geometric_fiber_stalks K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 (hA j) d hd).trans h, rfl⟩

theorem zero_mem_stalk_filtration (r : ℝ) : (0 : S) ∈ proper_of_geometric_fiber_stalks K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem add_mem_adjoin_filtration {r : ℝ} {z z' : S} (hz : z ∈ proper_of_geometric_fiber_stalks K n T θ N r)
    (hz' : z' ∈ proper_of_geometric_fiber_stalks K n T θ N r) :
    z + z' ∈ proper_of_geometric_fiber_stalks K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem smul_mem_stalk_filtration {r : ℝ} (k : K) {z : S} (hz : z ∈ proper_of_geometric_fiber_stalks K n T θ N r) :
    k • z ∈ proper_of_geometric_fiber_stalks K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem sum_mem_stalk_filtration {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ proper_of_geometric_fiber_stalks K n T θ N r) :
    ∑ i ∈ t, f i ∈ proper_of_geometric_fiber_stalks K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_stalk_filtration r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_adjoin_filtration (h i (Finset.mem_insert_self i t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eval_mul_mem_stalk_filtration [Fact p.Prime] {r d : ℝ} {Q : Pol_101 K (fun _ : Fin s => n)} (hQ : Q ∈ weight_filtration_1 p _ K 1 d) {z : S}
    (hz : z ∈ proper_of_geometric_fiber_stalks K n T θ N r) :
    ev K _ T Q * z ∈ proper_of_geometric_fiber_stalks K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mul_mem_weight_filtration_add_2 hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem pow_mem_adjoin_filtration_zero [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ proper_of_geometric_fiber_stalks K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using constant_mem_unit_weight_filtration (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem pow_mem_adjoin_filtration [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → Pol_101 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weight_filtration_1 p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) (e : ℕ) :
    θ ^ e ∈ proper_of_geometric_fiber_stalks K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact reduced_period_matrix_monotone (by positivity) (pow_mem_adjoin_filtration_zero he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ proper_of_geometric_fiber_stalks K n T θ N ((N + m : ℕ) * w) →
        -z ∈ proper_of_geometric_fiber_stalks K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using smul_mem_stalk_filtration (-1 : K) hz
    refine hneg _ (sum_mem_stalk_filtration _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := eval_mul_mem_stalk_filtration (hω k) (ih (k + m) (by omega))
    refine reduced_period_matrix_monotone ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem adjoin_filtration_weight_bound [Fact p.Prime] {g : ℕ} (ω : Fin N → Pol_101 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weight_filtration_1 p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ SeparatingFormFamily.witt_evaluation_submodule p K n (fun o : Option (Fin s) => o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ proper_of_geometric_fiber_stalks K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sum_mem_stalk_filtration _ _ fun a ha => ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ r := (mem_iff_support_weight_le.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine smul_mem_stalk_filtration _ ?_
  rcases SeparatingFormFamily.eval_teichmuller_option p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact zero_mem_stalk_filtration _
  have hb : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 b := degree_nonneg_of_effective (fun _ => zero_le_one) b
  have parabolic_lie_automorphism_iff_real : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have h_monic_17 : monomial b (1 : K) ∈ weight_filtration_1 p (fun _ : Fin s => n) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 b) := mem_iff_support_weight_le.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := eval_mul_mem_stalk_filtration h_monic_17 (pow_mem_adjoin_filtration (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine reduced_period_matrix_monotone ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_condition_3
