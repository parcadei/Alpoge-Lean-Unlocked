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
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def exponent_inclusion (h : ∀ l, h_loc_2562 l ≤ dep l) : Mat_100 h_loc_2562 →+ Mat_100 dep :=
  up (exists_adjoin_lift h) fun v => p ^ (dep v.1.1 - h_loc_2562 v.1.1)

theorem polynomial_lift_injective (h : ∀ l, h_loc_2562 l ≤ dep l) : Function.Injective (exponent_inclusion p h) :=
  up_injective_1 (adjoin_lift_injective h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem adjoin_rank_invariant (h : ∀ l, h_loc_2562 l ≤ dep l) (a : Mat_100 h_loc_2562) : finrank_adjoin_le_card_of_galois_labels p 1 (exponent_inclusion p h a) = finrank_adjoin_le_card_of_galois_labels p 1 a := by
  refine weight_up_eq (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - h_loc_2562 l) * (p : ℝ) ^ h_loc_2562 l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [exists_adjoin_lift, exists_monic_division_degree_bound, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def box_parametrization_bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : RelationTerm dep := ⟨(l, 0), h0 l⟩

theorem scaled_weight_eq_degree (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (up (box_parametrization_bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [finrank_adjoin_le_card_of_galois_labels, weight_up_eq (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [box_parametrization_bot, exists_monic_division_degree_bound, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem exists_depth_decrement [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem frobenius_scaling_add {S : Type} [CommRing S] (i : ι → ℕ) (x y : WittCoordinateLift p ι S) :
    WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i (x + y) = WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i x + WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem support_polynomial_top_coeff {A : Type} [CommRing A] (v : RelationTerm dep) :
    (exists_universal_support_polynomial p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [exists_universal_support_polynomial, hj]

variable {h : ∀ l, h_loc_2562 l ≤ dep l} {φ : Pol_101 K h_loc_2562 →ₐ[K] Pol_101 K dep}

theorem eval_frobenius_scaling (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : WittCoordinateLift p ι S) (Q : Pol_101 K h_loc_2562) :
    ev K dep z (φ Q) = ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, ev_variable, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff]
  rfl

theorem support_polynomial_eval (R : Pol_101 K dep) :
    ev K dep (WittCoordinateLift.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (Pol_101 K dep) (Pol_101 (Pol_101 K dep) dep) (ev K dep (exists_universal_support_polynomial p dep K) R) :=
        (map_coordinate_eval _ _ R).symm
    _ = C R := by rw [eval_elimination_coordinate]; rfl

theorem polynomial_image_eq_sum [CharP K p] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    (Q : Pol_101 K h_loc_2562) {s : Finset (Mat_100 h_loc_2562)} (hs : (eventually_distance_bound_of_rationality p h_loc_2562 K Q).support ⊆ s) :
    eventually_distance_bound_of_rationality p dep K (φ Q) = ∑ I ∈ s, monomial (exponent_inclusion p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : RelationTerm h_loc_2562, ev K h_loc_2562 (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => dep l - h_loc_2562 l) (exists_universal_support_polynomial p dep (Pol_101 K dep)))
      (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1) := fun v => by
    rw [ev_variable, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, WittVector.iterate_frobenius_coeff,
      ← support_polynomial_top_coeff (p := p) (A := Pol_101 K dep) (exists_adjoin_lift h v)]
    rfl
  rw [eventually_distance_bound_of_rationality, eval_frobenius_scaling hφ, frobenius_scaling_add, exists_eval_sub_eq_sum _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_monomial_of_map_var_pow hu, ← eval_frobenius_scaling hφ, support_polynomial_eval, C_mul_monomial, mul_one]; rfl

theorem map_adjoint_polynomial [CharP K p] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    (I : Mat_100 h_loc_2562) (Q : Pol_101 K h_loc_2562) : φ (D p K I Q) = D p K (exponent_inclusion p h I) (φ Q) := by
  classical
  rw [derivation_eq_sum_pderiv_1 (exponent_inclusion p h I), polynomial_image_eq_sum hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (polynomial_lift_injective h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem map_mem_threshold_ideal [CharP K p] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    {c : ℝ} {Q R : Pol_101 K h_loc_2562} (hR : R ∈ polynomial_threshold_ideal p c Q) : φ R ∈ polynomial_threshold_ideal p c (φ Q) := by
  have key : polynomial_threshold_ideal p c Q ≤ (polynomial_threshold_ideal p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_adjoint_polynomial hφ]
    exact derivation_of_witt_relations ((adjoin_rank_invariant h I).trans_le hI) _
  exact key hR

theorem frobenius_substitution_bound [Finite ι] (hφ : ∀ v, φ (X v) = X (exists_adjoin_lift h v) ^ p ^ (dep v.1.1 - h_loc_2562 v.1.1))
    {R : Pol_101 K dep} {γ : ℝ} (hγ : R ∈ weighted_polynomial_subspace p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : RelationTerm dep, h_loc_2562 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : RelationTerm dep, p ^ (dep w.1.1 - h_loc_2562 w.1.1) ∣ b w) :
    ∃ Q ∈ weighted_polynomial_subspace p h_loc_2562 K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (exists_adjoin_lift h) (fun v : RelationTerm h_loc_2562 => p ^ (dep v.1.1 - h_loc_2562 v.1.1)) a = b := fun b hb =>
    exists_scaled_weights_with_log_bound (adjoin_lift_injective h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (exists_adjoin_lift h v)
  obtain ⟨Q, hQ, hs⟩ := exists_preimage_of_support_lift hφ hpre
  exact ⟨Q, mem_weighted_polynomial_subspace_iff.2 fun a ha => (adjoin_rank_invariant h a).symm.trans (mem_weighted_polynomial_subspace_iff.1 hγ _ (hs a ha)), hQ⟩

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialCoefficients
