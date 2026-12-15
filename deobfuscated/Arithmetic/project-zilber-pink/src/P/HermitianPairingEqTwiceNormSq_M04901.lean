module
public import P.EigenvalueValuationEqOfIntegralLeftMul_M19792

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property
open MvPolynomial MultivariatePolynomial_2

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section exists_surjective_witt_lift
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : Mri_100 S} {m : ℕ} {σ : Type}

theorem witt_coefficient_int_cast (c : ℤ) : witt_coefficient_condition Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | succ k ih => simpa using ih.add witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | pred k ih => simpa [sub_eq_add_neg] using ih.add witt_coefficient_condition.tendsto_of_flat_valuation_transfer.exi_106

theorem witt_coefficient_condition_aeval (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, witt_coefficient_condition Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    witt_coefficient_condition Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine witt_coefficient_condition.pol_100 fun a ha => ?_
  have key (s : Finset σ) : witt_coefficient_condition Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using witt_coefficient_condition.tendsto_of_flat_valuation_transfer) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((witt_coefficient_int_cast _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem witt_congruence_aeval_sub (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, witt_coefficient_condition Φ 0 m (c i)) (hu : ∀ i, witt_coefficient_condition Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    witt_coefficient_condition Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : witt_coefficient_condition Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have h_loc_21733 := (witt_coefficient_condition_aeval hm le_rfl hc (le_refl P.totalDegree)).ideal_morphism_transport (mul_zero _)
    have h := ((hP.mul (hu0 i)).ideal_morphism_transport (add_zero γ)).add ((h_loc_21733.mul (hu i)).ideal_morphism_transport (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem aeval_integer_witt_lift (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (integer_witt_lift p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, map_aeval_int]
  rfl

theorem frobenius_scaling_integer_lift {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k (integer_witt_lift p S z) = integer_witt_lift p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem frobenius_scaling_sub {ι : Type} (k : ι → ℕ) (x y : WittCoordinateLift p ι S) :
    WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k (x - y) = WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k x - WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem frobenius_scaling_coeff_1 [CharP S p] {ι : Type} (k : ι → ℕ) (x : WittCoordinateLift p ι S) (l : ι) (j : ℕ) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem frobenius_coeff_mem_filtration [CharP S p] {ι : Type} (k : ι → ℕ) (x : WittCoordinateLift p ι S) (l : ι) {γ : ℤ}
    (h : witt_coefficient_condition Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [frobenius_scaling_coeff_1, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end exists_surjective_witt_lift

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def hermitian_pairing_eq_twice_norm_sq (Ξ : ι → MvPolynomial (Fin d) ℤ) : WittCoordinateLift p ι (Pol_101 K fun _ : Fin d => n) :=
  WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => aeval (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem eval_subst_and_chain_rule (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : Pol_101 K dep) :
    ev K _ (integer_witt_lift p K z) (ev K dep (hermitian_pairing_eq_twice_norm_sq p n K dep Ξ) R) =
      ev K dep (integer_witt_lift p K fun l => eval z (Ξ l)) R := by
  have h_loc_23822 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (integer_witt_lift p K z) : _ →+* K)
        (aeval (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [map_aeval_int, map_aeval_int, ← aeval_integer_witt_lift, map_aeval_int]
    congr 2
    funext i
    exact truncate_eval_universal_witt (K := K) (dep := fun _ : Fin d => n) (integer_witt_lift p K z) i
  rw [map_coordinate_eval, ← frobenius_scaling_integer_lift fun l => n - dep l]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (h_loc_23822 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, integer_witt_lift] at hj
  simp only [WittVector.coeff_truncate, hermitian_pairing_eq_twice_norm_sq, WittCoordinateLift.map, WittVector.map_coeff, frobenius_scaling_coeff_1, map_pow,
    integer_witt_lift, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sum_coordinate_weights_eq_weight (hn : ∀ l, dep l ≤ n) (a : Mat_100 dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (exists_ring_maps_with_nilpotent_images p a l : ℤ) : ℤ) : ℝ) * p = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [adjoint_weight_one_eq_sum]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem scaled_exponent_weight_eq (a : Mat_100 fun _ : Fin d => n) :
    ((Finsupp.weight (weighted_monomial_index p n Finset.univ) a : ℕ) : ℝ) * p = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ n := by
  simpa [univ_coefficient_eq_one] using
    weight_mul_prime_eq (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem eval_mem_degree_filtration (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h_loc_23822 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : Pol_101 K dep} (hR : R ∈ weight_filtration_1 p dep K 1 N) :
    ev K dep (hermitian_pairing_eq_twice_norm_sq p n K dep Ξ) R ∈ weight_filtration_1 p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ).F := monotone_weight_filtration _
  have hw (j : ℕ) (i : Fin d) : witt_coefficient_condition (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (exists_universal_support_polynomial p (fun _ : Fin d => n) K i) := by
    simpa using witt_coeff_universal_support (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (hermitian_pairing_eq_twice_norm_sq p n K dep Ξ) R ∈
      (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_eval_mem_filtration _ hm (fun c => constant_mem_weight_zero_2 _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => frobenius_coeff_mem_filtration (fun l => n - dep l) (fun l => aeval (exists_universal_support_polynomial p _ K) (Ξ l)) l
        (witt_coefficient_condition_aeval hm zero_le_one (hw j) (h_loc_23822 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (exists_ring_maps_with_nilpotent_images p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ n) := by
      rw [← sum_coordinate_weights_eq_weight hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact mem_iff_support_weight_le.1 hR a ha
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := mem_weight_filtration_iff_1.1 hΦ a ha
  rw [weight_int_cast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, scaled_exponent_weight_eq] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem eval_mem_witt_weight_filtration (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : Pol_101 K dep}
    (hR : R ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (hermitian_pairing_eq_twice_norm_sq p n K dep Ξ) R ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := witt_complexity_filtration (fun _ : Fin d => n) K n Finset.univ (integer_witt_lift p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotone_weight_filtration _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K ω) (algebraMap K _ c) ∈ (weighted_polynomial_filtration_1 K _).F 0
    rw [AlgHom.commutes]; exact constant_mem_weight_zero_2 _ c
  set η : WittCoordinateLift p ι (Pol_101 K fun _ : Fin d => n) := WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l)
    ((fun l => aeval (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)) - integer_witt_lift p _ fun l => eval ω (Ξ l))
    with hη
  have e : hermitian_pairing_eq_twice_norm_sq p n K dep Ξ = WittCoordinateLift.map (algebraMap K _) (integer_witt_lift p K fun l => eval ω (Ξ l)) + η := by
    rw [hermitian_pairing_eq_twice_norm_sq, hη, frobenius_scaling_sub, frobenius_scaling_integer_lift, WittCoordinateLift.map_integer_witt_lift, add_sub_cancel]
  have h : ev K dep η (trdeg_of_independent_coordinate_polynomials dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine witt_eval_mem_filtration Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_mem_filtration (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, integer_witt_lift, ← aeval_integer_witt_lift]
      refine witt_congruence_aeval_sub hm (by norm_num) (fun i => witt_coefficient_int_cast _) (fun i => ?_) _
      have hi := witt_coordinate_difference (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (integer_witt_lift p K ω) i (hj.trans_le (hn l))
      rwa [WittCoordinateLift.map_integer_witt_lift, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_coordinate_weights_eq_weight hn]
      gcongr
      exact mem_weight_submodule_iff.1 hR a ha
  rw [eval_translate_witt, ← e] at h
  refine mem_weight_submodule_iff.2 fun a ha => ?_
  have h1 := mem_weight_filtration_iff_1.1 h a ha
  have h2 : Finsupp.weight (fun v => -(weighted_monomial_index p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (weighted_monomial_index p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_int_cast]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    scaled_exponent_weight_eq] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property
