import P.FermionicVacuumRelations_M45729
import P.IsDependentOverSetMono_M79974
import P.BinaryPolynomial_M45247

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.AnalyticPolynomialBounds
open MvPolynomial Finset AckermannBounds_1
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding scaled_corrections_mem_valuation_subring finite_place_chordal_distance_properties)
open finite_scale_index.Z.polynomial_ideal_degree_condition (iterated_ratio_closure transform_bivariate)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem valuation_sum_le_bound {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem exists_monic_of_mem_valuation_subrings {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using valuation_sum_le_bound e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem coordinate_derivative_of_simple_root {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have exi_122 := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) exi_122)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left exi_122 (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using exi_122
  have p := pow_pos (one_pos.trans_le z) d
  have := valuation_sum_le_bound e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg exi_122 p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) exi_122
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem valuation_lifting_of_independent_triple : saturation_equivalence_for_tripotent_data := fun k σ _ R Q v s y ω exi_138 n al local_congruence_of_intertwining dq zero_free_polydisc_iff_ring_bifiltration s0 u hy eq => by
  have e := Real.one_le_exp s0
  have shifted_commutator_sandwich_eq_zero : ∀ c : k, is_dependent_over_set R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := coordinate_derivative_of_simple_root e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => exists_monic_of_mem_valuation_subrings e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (exists_monic_of_mem_valuation_subrings e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((zero_free_polydisc_iff_ring_bifiltration i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := coordinate_derivative_of_simple_root e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ exists_uniform_valuation_bound_of_is_algebraic R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (valuation_sum_le_bound e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (support_card_and_exponents_le n (zero_free_polydisc_iff_ring_bifiltration i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (shifted_commutator_sandwich_eq_zero _ ((zero_free_polydisc_iff_ring_bifiltration i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [local_congruence_of_intertwining.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (special_linear_small_rank (k := 2) exi_138)))
  have := is_unit_factorial_of_le_1 R
  have : 3 * R + 3 ≤ exists_uniform_valuation_bound_of_is_algebraic R := by nlinarith [reduced_gram_coordinate_bound R]
  exact le_trans (by omega) (mat_101 (a := 3) (x := exists_uniform_valuation_bound_of_is_algebraic R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def PolynomialExpressionBound (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := ClosedProjectiveEmbedding f N (2 ^ N)
theorem PolynomialExpressionBound.up (h : ClosedProjectiveEmbedding f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : PolynomialExpressionBound L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem PolynomialExpressionBound.mul (h : PolynomialExpressionBound N f) (h' : PolynomialExpressionBound M g) : PolynomialExpressionBound (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem PolynomialExpressionBound.add (h : PolynomialExpressionBound N f) (h' : PolynomialExpressionBound N g) : PolynomialExpressionBound (N + 1) (f + g) := PolynomialExpressionBound.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem PolynomialExpressionBound.exi_106 (h : PolynomialExpressionBound N f) : PolynomialExpressionBound N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem PolynomialExpressionBound.exists_polynomial_lift_with_support (h : PolynomialExpressionBound N f) (r : σ → τ) : PolynomialExpressionBound N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem PolynomialExpressionBound.aev_100 (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (h : PolynomialExpressionBound N f) (i : σ) : PolynomialExpressionBound (N + N) (pderiv i f) :=
  PolynomialExpressionBound.up (N := N) (M := N + N) (by rw [pow_add]; exact (projection_eq_of_bracket_eq_zero σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem root_element_polynomial_bound : PolynomialExpressionBound N (1 : MvPolynomial σ ℤ) := PolynomialExpressionBound.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem degree_bound_of_polynomial_relation : PolynomialExpressionBound N (0 : MvPolynomial σ ℤ) := PolynomialExpressionBound.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def DifferentialGeneratingSystem (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, PolynomialExpressionBound N a ∧ PolynomialExpressionBound N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem PolynomialExpressionBound.exists_fraction_of_adjoin_eq (h : PolynomialExpressionBound N f) : DifferentialGeneratingSystem e N (aeval e f) := ⟨f, 1, h, root_element_polynomial_bound, by simp, by simp⟩
theorem finrank_map_of_injective_on : DifferentialGeneratingSystem e N 0 := by simpa using (degree_bound_of_polynomial_relation (N := N)).exists_fraction_of_adjoin_eq (e := e)
theorem quadratic_form_column_eq_one : DifferentialGeneratingSystem e N 1 := by simpa using (root_element_polynomial_bound (N := N)).exists_fraction_of_adjoin_eq (e := e)
theorem DifferentialGeneratingSystem.up (h : DifferentialGeneratingSystem e N q) (l : N ≤ M) : DifferentialGeneratingSystem e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, PolynomialExpressionBound.up x l l, PolynomialExpressionBound.up y l l, z⟩
theorem DifferentialGeneratingSystem.mul (h : DifferentialGeneratingSystem e N p) (h' : DifferentialGeneratingSystem e M q) : DifferentialGeneratingSystem e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem DifferentialGeneratingSystem.add (h : DifferentialGeneratingSystem e N p) (h' : DifferentialGeneratingSystem e M q) : DifferentialGeneratingSystem e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), PolynomialExpressionBound.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem DifferentialGeneratingSystem.exi_106 (h : DifferentialGeneratingSystem e N q) : DifferentialGeneratingSystem e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.exi_106, y, z, by rw [map_neg, neg_mul, w]⟩
theorem DifferentialGeneratingSystem.exi_104 (h : DifferentialGeneratingSystem e N q) : DifferentialGeneratingSystem e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem affine_coordinate_expansion (t : Finset τ) {x : τ → K} (h : ∀ i, DifferentialGeneratingSystem e N (x i)) : DifferentialGeneratingSystem e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact finrank_map_of_injective_on
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem differential_generators_prod (t : Finset τ) {x : τ → K} (h : ∀ i, DifferentialGeneratingSystem e N (x i)) : DifferentialGeneratingSystem e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact quadratic_form_column_eq_one
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem differential_generators_det {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, DifferentialGeneratingSystem e N (A i j)) : DifferentialGeneratingSystem e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (affine_coordinate_expansion (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := differential_generators_prod univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.exi_106
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem value_direct_sum_ge_log_card (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem DifferentialGeneratingSystem.aev_100 (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, DifferentialGeneratingSystem e (N + N) (d (e j))) (h : DifferentialGeneratingSystem e N q) : DifferentialGeneratingSystem e (13 * N ^ 2) (d q) := by
  have k : ∀ a, PolynomialExpressionBound N a → DifferentialGeneratingSystem e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [value_direct_sum_ge_log_card]
    exact (affine_coordinate_expansion univ fun j => (x.aev_100 projection_eq_of_bracket_eq_zero j).exists_fraction_of_adjoin_eq.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).exi_106).mul y.exists_fraction_of_adjoin_eq.exi_104).up (by nlinarith)
theorem smooth_exterior_expression (p1 : scaled_corrections_mem_valuation_subring) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) : iterated_ratio_polynomial_fraction_bounds := fun K κ _ _ _ s R δ e I exi_138 n st eq m l => by
  classical
  have is_unit_lead_of_sign_blocks : 65536 ≤ R := exi_138
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have projective_family_weight_2 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, DifferentialGeneratingSystem e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := value_direct_sum_ge_log_card (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [definable_formula_exists_arrays, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((PolynomialExpressionBound.aev_100 projection_eq_of_bracket_eq_zero bracket_quadratic_form_le (some a)).exists_polynomial_lift_with_support fun o => o.elim j I).exi_106, (PolynomialExpressionBound.aev_100 projection_eq_of_bracket_eq_zero bracket_quadratic_form_le none).exists_polynomial_lift_with_support fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, iterated_ratio_closure δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ exists_uniform_valuation_bound_of_is_algebraic^[3 * m + 1] R ∧ ∀ q ∈ T, DifferentialGeneratingSystem e (exists_uniform_valuation_bound_of_is_algebraic^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, DifferentialGeneratingSystem e (exists_uniform_valuation_bound_of_is_algebraic R) (e j) := fun j => by
        simpa using (PolynomialExpressionBound.up (f := X j) (N := 1) (M := 0) (L := exists_uniform_valuation_bound_of_is_algebraic R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (translated_subobject_le R))
          (Nat.zero_le _)).exists_fraction_of_adjoin_eq (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [iterated_ratio_closure, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ exists_uniform_valuation_bound_of_is_algebraic R by nlinarith [reduced_gram_coordinate_bound R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).exi_104]
    | succ m ih =>
      obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := ih
      have l := le_iterate_bounded_step (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize exists_uniform_valuation_bound_of_is_algebraic^[3 * m + 1] R = N at t2 matrix_submodule_bound_combined l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ exists_uniform_valuation_bound_of_is_algebraic N := (Fintype.card_piFinset_const T s).trans_le (pow_le_span_bounded_monomials (by omega) (by omega))
      have has_deriv_at_linear_exp_action : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, DifferentialGeneratingSystem e (N.factorial * (N * (13 * N ^ 2) + 1)) (transform_bivariate δ x) := fun x h =>
        (differential_generators_det fun a b => (matrix_submodule_bound_combined _ (Fintype.mem_piFinset.1 h b)).aev_100 (δ a) projection_eq_of_bracket_eq_zero (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (projective_family_weight_2.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (projective_family_weight_2.trans l))))
      have two : ∀ a b, a ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic N) → b ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic N) → a + b ≤ exists_uniform_valuation_bound_of_is_algebraic^[3] N := fun a b x y =>
        show a + b ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic N)) by nlinarith [reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic N))]
      have norm_sq_mul_pow_le_sum_of_squares : N.factorial * (N * (13 * N ^ 2) + 1) ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic N) := mat_101 (is_unit_factorial_of_le_1 N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (pow_le_span_bounded_monomials (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => transform_bivariate δ x / transform_bivariate δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (le_iterate_bounded_step 2 N)) ((card_image₂_le _ _ _).trans (mat_101 c c))), fun q h => ?_⟩
      · rw [iterated_ratio_closure, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (matrix_submodule_bound_combined q h).up (le_iterate_bounded_step 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((has_deriv_at_linear_exp_action x a).mul (has_deriv_at_linear_exp_action x' b).exi_104).up (two _ _ norm_sq_mul_pow_le_sum_of_squares norm_sq_mul_pow_le_sum_of_squares)
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := key m
  have top : exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' exists_uniform_valuation_bound_of_is_algebraic]
    refine (iterate_le_ackermann _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((iterate_le_succ_level (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (reduced_gram_coordinate_bound R)
  generalize exists_uniform_valuation_bound_of_is_algebraic^[3 * m + 1] R = N at t2 matrix_submodule_bound_combined top
  have zero_free_polydisc_iff_ring_bifiltration : ∀ a : MvPolynomial κ ℤ, PolynomialExpressionBound N a → ZeroFreePolydisc (A 1 R) a := fun a h =>
    closed_projective_embedding_mono ⟨(p1 κ a N _ h).1.trans (translated_subobject_le N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact is_dependent_over_set_mono_1 (exists_int_eq_coordinate (K := ℤ) this Nat.one_le_two_pow) (pow_le_span_bounded_monomials (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((translated_subobject_le N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := matrix_submodule_bound_combined q h; ⟨a, b, zero_free_polydisc_iff_ring_bifiltration a x, zero_free_polydisc_iff_ring_bifiltration b y, z⟩⟩
end PolynomialMethods.Z.AnalyticPolynomialBounds
