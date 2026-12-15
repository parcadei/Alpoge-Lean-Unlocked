module
public import P.WeightSingle_M29515
public import P.UpInjective_M21827

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialCoefficients
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep h_loc_2562 : ι → ℕ} {K : Type} [Field K]

def exists_adjoin_lift (h : ∀ l, h_loc_2562 l ≤ dep l) (v : RelationTerm h_loc_2562) : RelationTerm dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem adjoin_lift_injective (h : ∀ l, h_loc_2562 l ≤ dep l) : Function.Injective (exists_adjoin_lift h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : RelationTerm dep => w.1) huv)

variable (p) in
def exponent_inclusion (h : ∀ l, h_loc_2562 l ≤ dep l) : Mat_100 h_loc_2562 →+ Mat_100 dep :=
  up (exists_adjoin_lift h) fun v => p ^ (dep v.1.1 - h_loc_2562 v.1.1)

theorem polynomial_lift_injective (h : ∀ l, h_loc_2562 l ≤ dep l) : Function.Injective (exponent_inclusion p h) :=
  up_injective_1 (adjoin_lift_injective h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem adjoin_rank_invariant (h : ∀ l, h_loc_2562 l ≤ dep l) (a : Mat_100 h_loc_2562) : finrank_adjoin_le_card_of_galois_labels p 1 (exponent_inclusion p h a) = finrank_adjoin_le_card_of_galois_labels p 1 a := by
  refine weight_up_eq (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - h_loc_2562 v.1.1) * (p : ℝ) ^ h_loc_2562 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, exists_adjoin_lift, Nat.cast_pow]
  rw [hd]
  field_simp

def box_parametrization_bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : RelationTerm dep := ⟨(l, 0), h0 l⟩

theorem scaled_weight_eq_degree (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (up (box_parametrization_bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (weight_up_eq (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, box_parametrization_bot, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem exists_depth_decrement [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem frobenius_scaling_add {S : Type} [CommRing S] (i : ι → ℕ) (x y : WittCoordinateLift p ι S) :
    WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i (x + y) = WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i x + WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem support_polynomial_top_coeff {A : Type} [CommRing A] (v : RelationTerm dep) : (exists_universal_support_polynomial p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, h_loc_2562 l ≤ dep l} {φ : Pol_101 K h_loc_2562 →ₐ[K] Pol_101 K dep}

theorem eval_frobenius_scaling (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : WittCoordinateLift p ι S) (Q : Pol_101 K h_loc_2562) :
    ev K dep z (φ Q) = ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) z) Q := by
  have : (ev K dep z).comp φ = ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, ev_variable, ev_variable, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem support_polynomial_eval (R : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K)) R = C R := by
  have := map_coordinate_eval (IsScalarTower.toAlgHom K (Pol_101 K dep) (Pol_101 (Pol_101 K dep) dep)) (exists_universal_support_polynomial p dep K) R
  rw [eval_elimination_coordinate] at this
  exact this.symm

theorem polynomial_image_eq_sum [CharP K p] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1)) (Q : Pol_101 K h_loc_2562)
    {s : Finset (Mat_100 h_loc_2562)} (hs : (eventually_distance_bound_of_rationality p h_loc_2562 K Q).support ⊆ s) :
    eventually_distance_bound_of_rationality p dep K (φ Q) = ∑ I ∈ s, monomial (exponent_inclusion p h I) (φ (D p K I Q)) := by
  rw [eventually_distance_bound_of_rationality, eval_frobenius_scaling hφ, frobenius_scaling_add, exists_eval_sub_eq_sum _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) (exists_universal_support_polynomial p dep (Pol_101 K dep))) (monomial I 1) =
      monomial (exponent_inclusion p h I) 1 := by
    refine map_monomial_of_map_var_pow (fun v => ?_) I
    rw [ev_variable, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff, ← support_polynomial_top_coeff (p := p) (exists_adjoin_lift h v)]
    rfl
  rw [hm, ← eval_frobenius_scaling hφ, support_polynomial_eval, C_mul_monomial, mul_one]

theorem map_adjoint_polynomial [CharP K p] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1)) (I : Mat_100 h_loc_2562)
    (Q : Pol_101 K h_loc_2562) : φ (D p K I Q) = D p K (exponent_inclusion p h I) (φ Q) := by
  classical
  rw [derivation_eq_sum_pderiv_1 (exponent_inclusion p h I), polynomial_image_eq_sum hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ blo_104
  rw [coeff_monomial, ite_eq_right ((polynomial_lift_injective h).ne blo_104)]

theorem map_mem_threshold_ideal [CharP K p] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1)) {c : ℝ}
    {Q R : Pol_101 K h_loc_2562} (hR : R ∈ polynomial_threshold_ideal p c Q) : φ R ∈ polynomial_threshold_ideal p c (φ Q) := by
  have hle : polynomial_threshold_ideal p c Q ≤ (polynomial_threshold_ideal p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_adjoint_polynomial hφ]
    exact derivation_of_witt_relations (by rwa [adjoin_rank_invariant]) _
  exact hle hR

theorem frobenius_substitution_bound [Finite ι] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    {R : Pol_101 K dep} {γ : ℝ} (hγ : R ∈ weighted_polynomial_subspace p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : RelationTerm dep, h_loc_2562 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : RelationTerm dep, p ^ (dep w.1.1 - h_loc_2562 w.1.1) ∣ b w) :
    ∃ Q ∈ weighted_polynomial_subspace p h_loc_2562 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := exists_preimage_of_support_lift hφ (R := R) fun b hb =>
    exists_scaled_weights_with_log_bound (adjoin_lift_injective h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (exists_adjoin_lift h v)
  refine ⟨Q, mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_, hQ⟩
  rw [← adjoin_rank_invariant h]
  exact mem_weighted_polynomial_subspace_iff.1 hγ _ (hs a ha)

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialCoefficients
