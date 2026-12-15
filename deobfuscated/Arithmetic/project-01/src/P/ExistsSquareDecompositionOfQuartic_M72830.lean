import P.RelationsVanishIffActionsEq_M23608
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
variable {N L W c₀ p₀ : ℕ}
theorem ackermann_iterate_bound (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem matrix_pow_prod_add_single (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (ackermann_iterate_bound h (Nat.le_of_lt_succ k.1))
  have := q.trans (ackermann_iterate_bound h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem mul_le_pow_add (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (ackermann_iterate_bound h k))
theorem transform_pow (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (ackermann_iterate_bound h k))
theorem two_le_pow_of_pos (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace NumberFieldApproximationData
variable (w : NumberFieldApproximationData N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → base_field) (ε : ℝ)
def aeval_mem_span_of_quotient_span (j : ℕ) (t : Fin (w.n j)) : (Fin N → base_field) → base_field := valuation_bound_weighted_family (w.f' j) (w.A j t) (w.m j)
def SubspaceDivisorData (j : ℕ) : CanonicalAnticommutationRelations N := fun a b => ∀ t i, w.μ.loc_100 (cc i) (w.aeval_mem_span_of_quotient_span j t) a b ≤ ε
def rational_matrix_point_condition (j n : ℕ) : CanonicalAnticommutationRelations N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = mem_of_iterate_smul_relation w.f 0 a₀ j) ∧ AffineRelationSystem w.f' j n b ∧
  computable_triple_fst (mem_of_iterate_smul_relation w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.SubspaceDivisorData cc ε (j + i) (mem_of_iterate_smul_relation w.f j a i) (mem_of_iterate_smul_relation w.f' j b i)
def HomogeneousIsogenyWitness : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  arithmeticAction_1 (w.f' j) y = arithmeticAction_1 (w.f' j) y' → w.SubspaceDivisorData cc ε j (mem_of_iterate_smul_relation w.f 0 a₀ j) y → w.SubspaceDivisorData cc ε j (mem_of_iterate_smul_relation w.f 0 a₀ j) y' → y = y'
structure AnalyticParametrization [Fintype I] (e : ℕ) : Prop where
  s : HeightGrowthBounds w.f L W w.U
  s' : HeightGrowthBounds w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  paired_splitting_comparison : w.HomogeneousIsogenyWitness cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem quotient_span_power_relation (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    bounded_correction_condition w.E (W ^ e) (w.aeval_mem_span_of_quotient_span j t) (is_homogeneous_det_1 (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.matrix_bound_of_embedding_weights j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := polynomial_subring_over_intermediate_field w.E _) (local_automorphism_compatibility_det d.2.2.2 0) _, (k.2.2.2 t).2.trans (ackermann_iterate_bound h (by omega)),
    (totalDegree_pow _ _).trans (mul_le_pow_add h k.2.1 ((specialized_total_degree_le _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (eval_scaled_correction _ _ y).symm⟩
theorem double_le_scaled_pow (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (matrix_pow_prod_add_single h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem exists_analytic_parametrization_1 (hq : cubic_relation_height_bound) (exists_integral_regular_representation : exists_nonexceptional_coordinate_ratios) (differential_system_pairing : absolute_value_height_condition_6) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → base_field), w.AnalyticParametrization cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.double_le_scaled_pow h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have height_condition_finitely_generated_subfield : 4 ≤ W ^ (c₀ + 2) := mul_le_pow_add h (two_le_pow_of_pos h le_rfl) (two_le_pow_of_pos h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := exists_bounded_coefficient_family exists_integral_regular_representation differential_system_pairing w.μ w.degree_and_square_le.2 N height_condition_finitely_generated_subfield (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, mul_le_pow_add h le_rfl ((Fintype.card_fin _).trans_le (matrix_pow_prod_add_single h (mul_le_pow_add h
        (two_le_pow_of_pos h le_rfl) (transform_pow h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast height_condition_finitely_generated_subfield
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.aeval_mem_span_of_quotient_span j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using mul_le_pow_add h (w.matrix_bound_of_embedding_weights j hj).1 (two_le_pow_of_pos h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (eval_mem_of_local_compatibility ((w.matrix_bound_of_embedding_weights j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (eval_scaled_correction _ 0 _)).mp
        (eval_mem_of_local_compatibility (local_automorphism_compatibility_det (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.matrix_bound_of_embedding_weights j hj).2.2.1 _ (w.μ.nonarchimedean_sum_le_one_mul x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → base_field}
theorem rational_matrix_point_condition.left (h : w.rational_matrix_point_condition cc ε j n a b) (k : j + n ≤ L) : AffineRelationSystem w.f j n a ∧ computable_triple_fst (mem_of_iterate_smul_relation w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [iterate_shift_add] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem rational_matrix_point_condition.shift (s : HeightGrowthBounds w.f' L W w.U) (h : w.rational_matrix_point_condition cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.rational_matrix_point_condition cc ε (j + i) t (mem_of_iterate_smul_relation w.f j a i) (mem_of_iterate_smul_relation w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [iterate_shift_add, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← iterate_shift_add]; exact s.dynamical_setting_of_local_bounds (zero_le_one.trans s.one) k o e l
  · rw [← iterate_shift_add (j := j), ← iterate_shift_add (j := j), add_assoc]; exact c _ (by omega)
theorem rational_matrix_point_condition.le (s : HeightGrowthBounds w.f' L W w.U) (h : w.rational_matrix_point_condition cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.rational_matrix_point_condition cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem valuation_power_degree_eq (w : NumberFieldApproximationData N L W c₀ p₀) (k : j + n ≤ L) : (valuation_le_aeval_pow w.f' j n).d = (valuation_le_aeval_pow w.f j n).d :=
  valuation_transform_scaled_power fun i _ => (w.deg _ (by omega)).2.2.1
end NumberFieldApproximationData
theorem exists_successor_relation_system {f : ℕ → E291425.DifferentialLieComparison base_field N} {j n : ℕ} {b b' : Fin N → base_field} (e : arithmeticAction_1 (f j) b = arithmeticAction_1 (f j) b')
    (d : den (f j) b' ≠ 0) (o : AffineRelationSystem f j (n + 1) b) : AffineRelationSystem f j (n + 1) b' ∧ mem_of_iterate_smul_relation f j b' (n + 1) = mem_of_iterate_smul_relation f j b (n + 1) := by
  have k : ∀ t, mem_of_iterate_smul_relation f j b' (t + 1) = mem_of_iterate_smul_relation f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (arithmeticAction_1 _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def nondegenerate_matrix_conditions (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : NumberFieldApproximationData N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → base_field), w.AnalyticParametrization cc e →
  ∀ j, j + n ≤ L → invariant_form_coordinates (padic_matrix_polynomial_condition (w.rational_matrix_point_condition cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem nondegenerate_matrix_conditions_pred (g1 : extend_with_witnesses) (int : valuation_field_condition_14) (dom : local_conjugate_weight_compatibility) (deg : height_bound_condition_3) (fix : valuation_extension_hypothesis_5) (eventually_common_zero_condition : irreducibility_number_field_prime_condition) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : nondegenerate_matrix_conditions N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ nondegenerate_matrix_conditions N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := power_series_evaluation_of_implication g1 N
  obtain ⟨c₂, nb⟩ := coordinate_field_dominance_criterion deg dom fix N
  obtain ⟨c₃, eventually_common_zero_condition⟩ := exists_polynomial_controlling_local_statistics eventually_common_zero_condition N
  obtain ⟨c₄, co⟩ := binary_polynomial_bound int dom N
  obtain ⟨a, complex_linear_part_basis⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, exists_unique_adic_variable_lift⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have adjoint_translation_formula := two_le_pow_of_pos h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ exi_111 base_field (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have symmetric_shear_conjugation := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η adjoint_translation_formula ((H j (by omega)).top i (o.exists_computable_phase_bound (fun _ _ p => p.le B.s' hj
    (by omega)) (ackermann_iterate_bound h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.exists_computable_phase_bound (fun _ _ p => p) (matrix_pow_prod_add_single h le_rfl (transform_pow h le_rfl le_rfl) (by omega)))
  obtain ⟨def_101, ist_100⟩ := symmetric_shear_conjugation.projective_chart_valuation_estimate fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have norm_kronecker_eq_mul : ∀ s ≤ a, coordinate_pair_predicate_condition (mem_of_iterate_smul_relation w.f j ξ s) (mem_of_iterate_smul_relation w.f' j η s) (W ^ (t * c₄ + t)) (w.rational_matrix_point_condition cc _ (j + s) (n + (n₁ + 1))) ∧
      compatible_level_coordinates (mem_of_iterate_smul_relation w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ exi_111 base_field (Sum.elim (mem_of_iterate_smul_relation w.f j ξ s) (mem_of_iterate_smul_relation w.f' j η s)) ∧
      Top (padic_matrix_polynomial_condition (w.rational_matrix_point_condition cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (mem_of_iterate_smul_relation w.f j ξ s) (mem_of_iterate_smul_relation w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := coordinate_pair_predicate_condition.push (w.valuation_power_degree_eq (j := j) (n := s) (by omega)) (symmetric_shear_conjugation.mono (fun _ _ p => p) (mul_le_pow_add h le_rfl (mul_le_pow_add h
      (two_le_pow_of_pos h le_rfl) (B.s.degree_between_power_bounds (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (def_101.le l).valuation_le_aeval_pow.1 (ist_100.le l).valuation_le_aeval_pow.1
      (P' := w.rational_matrix_point_condition cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).valuation_le_aeval_pow.1, (p.2.1.le l).valuation_le_aeval_pow.1, by
        rw [((p.left hj).1.le l).valuation_le_aeval_pow.2, (p.2.1.le l).valuation_le_aeval_pow.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(def_101.le l).valuation_le_aeval_pow.2, (ist_100.le l).valuation_le_aeval_pow.2] at g
    have i' := compatible_coordinates_iff_minor_rank_ge.2 ((compatible_coordinates_iff_minor_rank_ge.1 i).trans (minor_rank_le_of_span (iterate_range_intertwining dom (def_101.le l))))
    have r' := r.trans (minor_rank_le_of_span (coordinate_range_lift_inclusion (iterate_range_intertwining dom (def_101.le l)) (iterate_range_intertwining dom (ist_100.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (ackermann_iterate_bound h (by omega))).on r'⟩
  obtain ⟨s, hs, η', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := nb _ _ w.f w.f' j a Ω ξ η adjoint_translation_formula (fun _ h => h.1) (def_101.le (by omega)) (ist_100.le (by omega))
    (norm_kronecker_eq_mul a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (norm_kronecker_eq_mul a le_rfl).2.2.1)
    ((transform_pow h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.degree_between_power_bounds (by omega)).1))
  obtain ⟨g, i', -, sum_vanishes_iff_on_uniqueness_sets⟩ := norm_kronecker_eq_mul s hs.le
  have integral_instance := ist_100 s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have exists_square_decomposition_of_quartic : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have exi_119 : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' exists_square_decomposition_of_quartic (Nat.le_add_left _ n)) le_rfl
  have d := B.s.degree_between_power_bounds l1
  have d' := transform_pow h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have cont_diff_at_smul_fderiv_apply : ∀ x y, w.rational_matrix_point_condition cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → WeightedIrreducibilityBounds (valuation_le_aeval_pow w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.cont_diff_at_smul_fderiv_apply l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := eventually_common_zero_condition _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.aeval_mem_span_of_quotient_span _ p.1) (two_le_pow_of_pos h (by omega)) ((transform_pow h le_rfl (by omega)).trans d.1) (w.valuation_power_degree_eq l1)
    (w.degree_and_square_le.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.double_le_scaled_pow h (by omega)) i'
    (fun p => ⟨_, w.quotient_span_power_relation h exi_119 p.1 e1, by rw [map_pow, eval_scaled_correction]; exact pow_ne_zero _ integral_instance⟩)
    (g.mono (fun x y p => ⟨cont_diff_at_smul_fderiv_apply x y p, B.s'.cont_diff_at_smul_fderiv_apply l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (ackermann_iterate_bound h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at bracket_quadratic_form_le
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := co (W ^ t) _ _ Ω _ _ η' q (two_le_pow_of_pos h (by omega)) (fun _ p => p.1.trans (ackermann_iterate_bound h (by omega)))
    (matrix_pow_prod_add_single h (bracket_quadratic_form_le.trans (mul_le_pow_add h ((Nat.mul_le_mul_right _ (w.matrix_bound_of_embedding_weights _ exi_119).1).trans B.card) d' le_rfl))
      (mul_le_pow_add h (two_le_pow_of_pos h le_rfl) (B.s'.deg _ exi_119).2 le_rfl) (by omega)) sum_vanishes_iff_on_uniqueness_sets integral_instance mixed_anticommutator_eq_scaled_delta y2 h_le_4472 definable_formula_exists_arrays
  obtain ⟨x, y, p, shifted_commutator_sandwich_eq_zero, mul_106⟩ := g ρ (r1.trans (transform_pow h le_rfl (by omega))) r2
  obtain ⟨y', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := add_le_mul_add_div x y shifted_commutator_sandwich_eq_zero mul_106 (p.2.1 0 (by omega))
  obtain ⟨h_le_5733, h_loc_19342⟩ := exists_successor_relation_system h_loc_6351 four_tuple_coordinates p.2.1
  have := eva_104 x y' determinant_product_equations_of_fintype unit_equation_ratio_height_le (cont_diff_at_smul_fderiv_apply x y p) (B.s'.cont_diff_at_smul_fderiv_apply l1 h_le_5733 (h_loc_19342 ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact map_zeta_ratio_inv_action (B.paired_splitting_comparison _ exi_119 a₀ b₀ dg y y' (p1 0 (by omega)) four_tuple_coordinates h_loc_6351
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem exists_square_decomposition_of_quartic (g1 : extend_with_witnesses) (int : valuation_field_condition_14) (dom : local_conjugate_weight_compatibility) (deg : height_bound_condition_3) (fix : valuation_extension_hypothesis_5) (eventually_common_zero_condition : irreducibility_number_field_prime_condition) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ nondegenerate_matrix_conditions N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ nondegenerate_matrix_conditions N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using complex_growth_of_finite_family (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact nondegenerate_matrix_conditions_pred g1 int dom deg fix eventually_common_zero_condition (by omega) a b
  exact this 0 N.zero_le

end AlgebraicCoordinates_1.K
