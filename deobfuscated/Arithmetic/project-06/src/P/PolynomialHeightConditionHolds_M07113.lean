import P.IterateVerschiebungCoeffEqZero_M34546

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section projective_valuation_criterion

theorem eval_eq_of_truncate_eq {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : WittCoordinateLift p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : Pol_101 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : RelationTerm (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem evaluation_comp_substitution {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} (z : WittCoordinateLift p ι' K)
    (R : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (P : Pol_101 K dep) :
    ev K h_loc_2562 z (ev K dep R P) = ev K dep (WittCoordinateLift.map (ev K h_loc_2562 z).toRingHom R) P := by
  change (ev K h_loc_2562 z).comp (aeval fun v : RelationTerm dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, WittCoordinateLift.map, WittVector.map_coeff]
  rfl

end projective_valuation_criterion

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def augment_witt_coordinates (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K) : WittCoordinateLift p (augmented_variable_index ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ augmented_exponent n k τ v) * x v

theorem scaled_coordinate_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K) (v : augmented_variable_index ι φ s) (j : ℕ) :
    (augment_witt_coordinates n k τ c x v).coeff j = c⁻¹ ^ (augmented_exponent n k τ v * p ^ j) * (x v).coeff j := by
  rw [augment_witt_coordinates, MultivariatePolynomial_2.teichmuller_mul_coeff_2, ← pow_mul]

theorem weighted_eval_monomial {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K)
    (b : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) (r : K) :
    ev K (fun _ : augmented_variable_index ι φ s => n) (augment_witt_coordinates n k τ c x) (monomial b r) =
      c⁻¹ ^ weighted_monomial_index p n k τ b * ev K (fun _ : augmented_variable_index ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, scaled_coordinate_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (augmented_exponent n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ weighted_monomial_index p n k τ b := by
    simp only [weighted_monomial_index, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem weighted_index_add_single {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) (m : ℕ) :
    weighted_monomial_index p n k τ (a + Finsupp.single (adjoint_relation_of_comparison n hn) m) = weighted_monomial_index p n k τ a + m := by
  rw [weighted_monomial_index, weighted_monomial_index, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [adjoint_relation_of_comparison, augmented_exponent, aeval_sum_eq_zero_iff]

theorem weighted_monomial_evaluation_1 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K)
    (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) (hF : ∀ a ∈ F.support, weighted_monomial_index p n k τ a ≤ N) :
    ev K (fun _ : augmented_variable_index ι φ s => n) (augment_witt_coordinates n k τ c x) (weighted_atlas_transform p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : augmented_variable_index ι φ s => n) x (weighted_atlas_transform p K n k hn τ N F) := by
  simp only [weighted_atlas_transform, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [weighted_eval_monomial, weighted_index_add_single, Nat.add_sub_cancel' (hF a ha)]

theorem weighted_transform_evaluation {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K)
    (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) (F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) :
    ev K (fun _ : augmented_variable_index ι φ s => n) x (weighted_atlas_transform p K n k hn τ N F) = ev K (fun _ : augmented_variable_index ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [weighted_atlas_transform, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : augmented_variable_index ι φ s => n) x (monomial (Finsupp.single (adjoint_relation_of_comparison n hn) (N - weighted_monomial_index p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x aeval_sum_eq_zero_iff).coeff 0) ^ (N - weighted_monomial_index p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem augmented_witt_evaluation [CharP K p] {n : ℕ} (x : WittCoordinateLift p (augmented_variable_index ι φ s) K) (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x aeval_sum_eq_zero_iff) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x aeval_sum_eq_zero_iff).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [augmented_witt_vector, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [augmented_witt_vector, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [augmented_witt_vector, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, truncate_verschiebung_pow]

theorem exists_truncated_witt_eval [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : WittCoordinateLift p (augmented_variable_index ι φ s) K)
    (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K (Sum.inl l) * augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p K n (exists_integral_lift_of_integer n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := augmented_witt_evaluation (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((exists_integral_lift_of_integer n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : augmented_variable_index ι φ s => n) x).toRingHom
        (augmented_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [augmented_witt_coordinate, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact one_add_pow_mul_negative_binomial_sum hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem weighted_monomial_index_le_1 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n))
    (h : finrank_adjoin_le_card_of_galois_labels p (augmented_weights n k τ) a ≤ E) : weighted_monomial_index p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : augmented_variable_index ι φ s, augmented_weights n k τ t = (augmented_exponent n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [augmented_weights, augmented_exponent]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (weighted_monomial_index p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * finrank_adjoin_le_card_of_galois_labels p (augmented_weights (m + 1) k τ) a := by
    simp only [weighted_monomial_index, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, exists_monic_division_degree_bound]
    field_simp
    ring
  have h' : (weighted_monomial_index p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : weighted_monomial_index p (m + 1) k τ a ≤ p ^ m * E)


theorem polynomial_height_condition_holds_8 : integer_witt_lift_eval_eq_zero := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep house_zero_2
  have ht : (q : ℤ) ^ polynomial_size_bound_of_real_parameter n k q J * z' aeval_sum_eq_zero_iff ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep aeval_sum_eq_zero_iff
  have hl : ∀ l, (q : ℤ) ^ (polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : PrimeLocalAnalysis.padic_matrix_set_transform p := ((z' aeval_sum_eq_zero_iff : ℤ) : PrimeLocalAnalysis.padic_matrix_set_transform p) with h_arg_12545
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' aeval_sum_eq_zero_iff := (CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ polynomial_size_bound_of_real_parameter n k q J * z' aeval_sum_eq_zero_iff :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ polynomial_size_bound_of_real_parameter n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : WittCoordinateLift p (augmented_variable_index ι φ s) (PrimeLocalAnalysis.padic_matrix_set_transform p) := integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z' with h_arg_1444
  have hx0 : (x aeval_sum_eq_zero_iff).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) (z' aeval_sum_eq_zero_iff)
    simp only [h_arg_1444, integer_witt_lift, h_arg_12545]
    exact h
  set x' := augment_witt_coordinates n k τ c x with h_arg_9439
  have hx' : (x' aeval_sum_eq_zero_iff).coeff 0 = 1 := by
    rw [h_arg_9439, scaled_coordinate_coeff, hx0]
    simp [augmented_exponent, aeval_sum_eq_zero_iff, hc]
  have hF : ∀ a ∈ (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P).support, weighted_monomial_index p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => weighted_monomial_index_le_1 hn k τ E a (((Finsupp.mem_supported (PrimeLocalAnalysis.padic_matrix_set_transform p) _).mp hP) ha)
  have hF0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x' (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) = 0 := by
    rw [← weighted_transform_evaluation hn k τ (p ^ (n - 1) * E) x' hx', h_arg_9439, weighted_monomial_evaluation_1 hn k τ _ c x _ hF]
    have h0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (weighted_atlas_transform p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (p ^ (n - 1) * E)
        (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0 := house_zero_2
    rw [h0, mul_zero]
  rw [show ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x' (augmented_variable_hom (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x').toRingHom
        (fun l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl l) *
          augmented_witt_coordinate (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l))) P from evaluation_comp_substitution x' _ P] at hF0
  rw [eval_eq_of_truncate_eq (w := integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := exists_truncated_witt_eval k τ x' hx' l
  have orbit_height : z' (Sum.inl l) ≡ z l * z' aeval_sum_eq_zero_iff ^ exists_integral_lift_of_integer n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' aeval_sum_eq_zero_iff ^ exists_integral_lift_of_integer n k τ l)
    have h2 := (ht.pow (exists_integral_lift_of_integer n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l) * z' (Sum.inl l) * z' aeval_sum_eq_zero_iff ^ exists_integral_lift_of_integer n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ polynomial_size_bound_of_real_parameter n k q J * z' aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) *
        WittVector.truncate n ((z' aeval_sum_eq_zero_iff : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ exists_integral_lift_of_integer n k τ l := by
    rw [witt_truncate_eq_of_congr n orbit_height]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) *
      WittVector.truncate n (x' aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ exists_integral_lift_of_integer n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ exists_integral_lift_of_integer n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) = _
      rw [map_pow]
    have e2 : x' aeval_sum_eq_zero_iff = WittVector.teichmuller p c⁻¹ * ((z' aeval_sum_eq_zero_iff : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' aeval_sum_eq_zero_iff : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end w_arith.E.finsupp_integer_weight_compatibility
