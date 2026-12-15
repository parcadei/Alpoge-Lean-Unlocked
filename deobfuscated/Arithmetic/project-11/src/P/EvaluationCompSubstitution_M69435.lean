import P.AtlasEndomorphism_M69338
import P.IterateVerschiebungCoeffEqZero_M51259
import Q.ArithmeticAction_M31110

noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 w_arith w_arith.E Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι φ : Type} {s : ℕ}

section projective_valuation_criterion

variable {p : ℕ} [Fact p.Prime]

private theorem eval_eq_of_truncate_eq {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : WittCoordinateLift p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : Pol_101 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem evaluation_comp_substitution {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ}
    (z : WittCoordinateLift p ι' K) (R : WittCoordinateLift p ι (Pol_101 K h_loc_2562)) (P : Pol_101 K dep) :
    ev K h_loc_2562 z (ev K dep R P) = ev K dep (WittCoordinateLift.map (ev K h_loc_2562 z).toRingHom R) P := by
  change (ev K h_loc_2562 z).comp (aeval fun v : RelationTerm dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, WittCoordinateLift.map, WittVector.map_coeff]
  rfl

end projective_valuation_criterion

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def scale_weierstrass_point (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittCoordinateLift p (tower_index ι φ s) K) :
    WittCoordinateLift p (tower_index ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ extended_weight_3 n k τ v) * x v

private theorem rescaled_witt_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittCoordinateLift p (tower_index ι φ s) K)
    (v : tower_index ι φ s) (j : ℕ) :
    (scale_weierstrass_point n k τ c x v).coeff j = c⁻¹ ^ (extended_weight_3 n k τ v * p ^ j) * (x v).coeff j := by
  rw [scale_weierstrass_point, MultivariatePolynomial_2.teichmuller_mul_coeff_2, ← pow_mul]

private theorem eval_scaled_monomial_1 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : WittCoordinateLift p (tower_index ι φ s) K) (b : Mat_100 (fun _ : tower_index ι φ s => n)) (r : K) :
    ev K _ (scale_weierstrass_point n k τ c x) (monomial b r) =
      c⁻¹ ^ weighted_degree_1 p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, rescaled_witt_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (extended_weight_3 n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ weighted_degree_1 p n k τ b := by
    simp only [weighted_degree_1, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem eval_scaled_weighted_transform {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : WittCoordinateLift p (tower_index ι φ s) K) (F : Pol_101 K (fun _ : tower_index ι φ s => n))
    (hF : ∀ a ∈ F.support, weighted_degree_1 p n k τ a ≤ N) :
    ev K _ (scale_weierstrass_point n k τ c x) (weighted_homogenization_2 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (weighted_homogenization_2 p K n k hn τ N F) := by
  rw [weighted_homogenization_2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : weighted_degree_1 p n k τ (a + Finsupp.single (uniform_relation_term n hn) (N -
      weighted_degree_1 p n k τ a)) = N := by
    rw [weighted_degree_1, map_add, ← weighted_degree_1, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [eval_scaled_monomial_1, hw]

omit [Fact p.Prime] in
private theorem eval_weighted_transform_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : WittCoordinateLift p (tower_index ι φ s) K) (hx : (x distinguished_tower_index).coeff 0 = 1)
    (F : Pol_101 K (fun _ : tower_index ι φ s => n)) :
    ev K _ x (weighted_homogenization_2 p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [weighted_homogenization_2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x distinguished_tower_index).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section exists_surjective_witt_lift

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem truncate_map_eval_eq {n : ℕ} (x : WittCoordinateLift p (tower_index ι φ s) K)
    (hx : (x distinguished_tower_index).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x distinguished_tower_index) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x distinguished_tower_index).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (tower_witt_vector (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [tower_witt_vector, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [tower_witt_vector, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [tower_witt_vector, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, truncate_verschiebung_pow]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem universal_support_polynomial_bound {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : WittCoordinateLift p (tower_index ι φ s) K) (hx : (x distinguished_tower_index).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K (Sum.inl l) *
          tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p K n (weighted_coordinate_degree n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x distinguished_tower_index) ^ weighted_coordinate_degree n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_map_eval_eq (n := n) x hx
  refine ⟨_, ?_, h1 ▸ one_add_pow_mul_negative_binomial_sum hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [tower_witt_polynomial, map_sum, map_mul, map_intCast, map_pow]

end exists_surjective_witt_lift

private theorem weighted_degree_le_prime_pow_mul {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : Mat_100 (fun _ : tower_index ι φ s => n))
    (h : finrank_adjoin_le_card_of_galois_labels p (prime_family_weight n k τ) a ≤ E) : weighted_degree_1 p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (weighted_degree_1 p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * finrank_adjoin_le_card_of_galois_labels p (prime_family_weight n k τ) a := by
    simp only [weighted_degree_1, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [prime_family_weight, extended_weight_3, exists_monic_division_degree_bound]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem specialize_option_vars_bound {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)}
    (hP : specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P ∈
      weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_family_weight (s := s) n k τ) E)
    {z' : tower_index ι φ s → ℤ}
    (hz' : weighted_congruence_relation q ((p : ℤ) ^ n) (tower_coordinates n k q J z u) (auxiliary_index_weight n k q J τ z u) z')
    (h0 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z')
      (tower_atlas (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ E (specialize_option_vars (s := s) p
        (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P)) = 0) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P = 0 := by
  set K := PrimeLocalAnalysis.padic_matrix_set_transform p
  set I := discretization_size n k q J
  have ht : (q : ℤ) ^ I * z' distinguished_tower_index ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' distinguished_tower_index
  set c : K := (z' distinguished_tower_index : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := integer_witt_lift p K z'
  set x' := scale_weierstrass_point n k τ c x
  have hx' : (x' distinguished_tower_index).coeff 0 = 1 := by
    have hx0 : (x distinguished_tower_index).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' distinguished_tower_index)
    rw [rescaled_witt_coeff, hx0]
    simp [extended_weight_3, distinguished_tower_index, hc]
  have hF0 : ev K _ x' (specialize_option_vars (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← eval_weighted_transform_eq hn k τ (p ^ (n - 1) * E) x' hx',
      eval_scaled_weighted_transform hn k τ _ c x (specialize_option_vars p K n k τ P) fun a ha =>
        weighted_degree_le_prime_pow_mul hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [specialize_option_vars, evaluation_comp_substitution, eval_eq_of_truncate_eq (w := integer_witt_lift p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := universal_support_polynomial_bound k τ x' hx' l
  have orbit_height : z' (Sum.inl l) ≡ z l * z' distinguished_tower_index ^ weighted_coordinate_degree n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * weighted_coordinate_degree n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ weighted_coordinate_degree n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' distinguished_tower_index) ^ weighted_coordinate_degree n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * weighted_coordinate_degree n k τ l) * z' (Sum.inl l) *
          z' distinguished_tower_index ^ weighted_coordinate_degree n k τ l := by ring
      _ ≡ z l * z' distinguished_tower_index ^ weighted_coordinate_degree n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' distinguished_tower_index) ^ weighted_coordinate_degree n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ weighted_coordinate_degree n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' distinguished_tower_index : WittVector p K)) ^ weighted_coordinate_degree n k τ l
    rw [map_mul, map_mul, witt_truncate_eq_of_congr n orbit_height, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end ExplicitBounds_1.polynomial_lifting_property
