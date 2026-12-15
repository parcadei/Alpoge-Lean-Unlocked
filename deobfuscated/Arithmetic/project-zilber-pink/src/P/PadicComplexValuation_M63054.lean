import P.MatrixBoundsOfEntrywiseApprox_M46554
import P.ExistsQuarticThetaRelation_M07759
import P.MatrixFinitenessHolds_M05009
import P.PolynomialMatrixCriterion_M49751
import P.PolynomialSpecializationConditionHolds_M60207
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology Kronecker
open PolynomialMatrix_4 (E ContainsSpecialLinear_1 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def PadicComplexValuation (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem PadicComplexValuation.mono (x : PadicComplexValuation i R f) (y : i ≤ j := by decide) : PadicComplexValuation j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem PadicComplexValuation.const (R c : ℕ) (x : Le 2 R c := by first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by assumption) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)) :
    PadicComplexValuation 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem PadicComplexValuation.analytic_at_matrix_of (R : ℕ) : PadicComplexValuation 0 R fun N => N := ⟨1, Le.exists_exponential_counting_parameters, fun N => by simp⟩
theorem PadicComplexValuation.mul : PadicComplexValuation i R f → PadicComplexValuation j R h → PadicComplexValuation (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem PadicComplexValuation.add : PadicComplexValuation i R f → PadicComplexValuation j R h → PadicComplexValuation (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.exists_exponential_counting_parameters, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem PadicComplexValuation.pow' {k : ℕ} : PadicComplexValuation i R f → Le j R k → PadicComplexValuation (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem PadicComplexValuation.pow (k : ℕ) (x : PadicComplexValuation i R f) (y : k ≤ 65536 := by decide) : PadicComplexValuation (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.bounded_projection_nat_cast y)
theorem PadicComplexValuation.comp : PadicComplexValuation i R f → PadicComplexValuation j R h → PadicComplexValuation (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (PadicComplexValuation.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem PadicComplexValuation.val {N : ℕ} (x : PadicComplexValuation i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.exists_exponential_counting_parameters).pow (a.mono (Nat.le_succ i))).hei_100 (b N)
end
theorem finite_matrix_cardinality_bound (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : PadicComplexValuation 6 R (norm_sq_mul_pow_le_sum_of_squares κ) :=
  ((PadicComplexValuation.const R _ (Le.norm_group_error_le (j := 0) (Le.measure_singleton_eq_zero h))).mul
    (((PadicComplexValuation.analytic_at_matrix_of R).add (PadicComplexValuation.const R 1)).pow' (Le.measure_singleton_eq_zero (j := 0) h))).mono
theorem finite_matrix_bound_of_card_le (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : PadicComplexValuation 7 R (analytic_growth_bound_of_local_estimates κ) :=
  ((finite_matrix_cardinality_bound R κ).comp ((PadicComplexValuation.const R (Fintype.card κ)).mul ((PadicComplexValuation.analytic_at_matrix_of R).mul (PadicComplexValuation.analytic_at_matrix_of R)))).mono
def ConvexCoordinateChart (g r R : ℕ) : Prop := Fintype.card (power_series_order_ideal g) ≤ R ∧ Fintype.card (power_series_order_ideal g × power_series_order_ideal g) ≤ R ∧ Fintype.card (power_series_order_ideal g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (power_series_order_ideal (g + r)) ≤ R ∧ Fintype.card (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) ≤ R
theorem convex_chart_of_exponential_bound {R₀ R : ℕ} (hB : ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : ConvexCoordinateChart g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (PolynomialMatrix_4.valuation_comparison_of_relations hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.measure_singleton_eq_zero hg | exact Le.measure_singleton_eq_zero hr | apply Le.mul | apply Le.add

theorem top_matrix_span_bound {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    finite_index_span_condition (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, rational_size_single_one i j⟩)
theorem finite_index_block_span (m1 : block_coordinate_linearity_and_recovery) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : finite_index_span_condition q 1) (hs : finite_index_span_condition s 1) :
    finite_index_span_condition (block_submodule (g := g) (r := r) m1 p q s) (1 + Fintype.card (power_series_order_ideal g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, rational_matrix_size_bound 1 a → rational_matrix_size_bound 1 v → rational_matrix_size_bound 1 S → rational_matrix_size_bound (1 + Fintype.card (power_series_order_ideal g) * (1 * 1)) (assemble_block_linear_map ℚ m1 ((0 : ℚ), a, v, S) : upper_half_plane_relation (g + r) ℚ) :=
    fun a v S x y z => by have := block_matrix_height_bound (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (upper_half_plane_relation (g + r) ℚ) := {A ∈ block_submodule m1 p q s | rational_matrix_size_bound (1 + Fintype.card (power_series_order_ideal g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (assemble_block_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ matrix_condition_zero matrix_condition_zero⟩) a h2))
    (push (s := Z) hs (assemble_block_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 matrix_condition_zero ⟨B, b, rfl⟩ matrix_condition_zero⟩) v h3))
    (push (s := Z) top_matrix_span_bound (assemble_block_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ matrix_condition_zero matrix_condition_zero ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := block_matrix_height_bound (g := g) (r := r) (k := 1) le_rfl matrix_condition_zero matrix_condition_zero matrix_condition_zero
    rwa [Nat.cast_one] at this
theorem mul_vec_low_eq_neg_smul (c : ℚ) (a v S) (j : Fin r) : bounded_aeval_of_common_denominator c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (spe_100 g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (spe_100 g r (.inr (.inl j))) 1 from rfl, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem exists_finite_index_block_bound (m1 : block_coordinate_linearity_and_recovery) (R : ℕ) (hd : ConvexCoordinateChart g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : finite_index_span_condition q 1) (hs : finite_index_span_condition s 1) :
    ∃ f, PadicComplexValuation 14 R f ∧ ∀ U N, BlockNormalFormConditions U N → finite_index_span_condition (U ⊓ block_submodule (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, derivation_six_eq_zero⟩ := hd
  exact ⟨_, ((finite_matrix_bound_of_card_le R _ derivation_six_eq_zero).comp ((PadicComplexValuation.analytic_at_matrix_of R).add ((finite_matrix_bound_of_card_le R _ derivation_six_eq_zero).comp ((PadicComplexValuation.const R 1).add
    ((PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g))).mul (PadicComplexValuation.const R (1 * 1))))))).mono,
    fun _ _ hU => finite_index_span_of_local_estimate (hU.log_quadratic_bound (block_normal_form_of_finite_span (finite_index_block_span m1 hp hq hs)))⟩
theorem exists_uniform_finite_index_bound (m1 : block_coordinate_linearity_and_recovery) (R : ℕ) (hd : ConvexCoordinateChart g r R) {𝔭 : Submodule ℚ (upper_half_plane_relation (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ rational_block_condition A) :
    ∃ f, PadicComplexValuation 17 R f ∧ ∀ U N, BlockNormalFormConditions U N → finite_index_span_condition (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := exists_finite_index_block_bound m1 R hd (.inr rfl) top_matrix_span_bound top_matrix_span_bound
  have valuation_bound_of_zero_free_polydisc := hd.2.2.2.2.1
  let Φ : upper_half_plane_relation (g + r) ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : BlockNormalFormConditions (LinearMap.ker Φ) (Fintype.card (power_series_order_ideal (g + r)) * (1 * 1) + Fintype.card (power_series_order_ideal (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact bounded_matrix_iff.2 fun a b => bounded_matrix_iff.1 (((rational_size_single_one a b).trdeg_of_independent_coordinate_polynomials.mul matrix_condition_pow_zero).add (matrix_condition_pow_zero.mul (rational_size_single_one a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (PadicComplexValuation.const R (Fintype.card (power_series_order_ideal (g + r)))).mul (PadicComplexValuation.const R (1 * 1))
  refine ⟨_, (pf.comp ((PadicComplexValuation.analytic_at_matrix_of R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ block_submodule m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (theta_elimination_iff m1).1 x
      exact (mem_submodule_iff_exists m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (mem_submodule_iff_exists m1).1 x.2
      exact ⟨-c, mul_vec_low_eq_neg_smul c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.log_quadratic_bound e)

theorem normalizer_block_normal_form (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, PadicComplexValuation 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    finite_index_span_condition 𝔪.toSubmodule N → BlockNormalFormConditions 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, PadicComplexValuation.mono ((PadicComplexValuation.const R (Fintype.card (n × n))).mul ((finite_matrix_bound_of_card_le R (n × n)).mul
    (((PadicComplexValuation.const R (Fintype.card n)).mul ((PadicComplexValuation.const R 1).mul (PadicComplexValuation.analytic_at_matrix_of R))).add
      ((PadicComplexValuation.const R (Fintype.card n)).mul ((PadicComplexValuation.analytic_at_matrix_of R).mul (PadicComplexValuation.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := block_normal_form_of_finite_span h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, rational_matrix_size_bound N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact bounded_matrix_iff.2 fun i j => (h1 l hl).val (((rational_size_single_one i j).mul hy).fg_adjoin_and_is_transcendence_basis (hy.mul (rational_size_single_one i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem special_linear_dimension_bound (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : ContainsSpecialLinear_1 R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : PolynomialMatrix_4.E 5 R₀ ≤ R) :
    ∃ f, PadicComplexValuation 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), DifferentialHeightData c Q χ → DifferentialHeightData c Q' χ' →
      (∀ x ∈ 𝒢, rational_box_approximation_of_definable_1 ℚ x ∈ U) → U ≤ Submodule.span ℚ (rational_box_approximation_of_definable_1 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ extend_matrix_subspace ℝ U, Q * exists_positive_trace_ratio x * Q' = rational_box_approximation_of_definable_1 ℝ E * z * rational_box_approximation_of_definable_1 ℝ E') → finite_index_span_condition U (f X) := by
  obtain ⟨C, d2, hC⟩ := polynomial_specialization_condition_holds_6 (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have analytic_complexity_bound : Fintype.card (m × n) ≤ R := (PolynomialMatrix_4.exists_alg_hom_of_relations 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, PadicComplexValuation.mono ((PadicComplexValuation.const R ⌈C⌉₊).mul ((((finite_matrix_cardinality_bound R (m × n)).pow 2).mul (PadicComplexValuation.const R (Fintype.card (m × n)))).add (PadicComplexValuation.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial => ?_⟩
  have hw := ((mul_vec_eq_zero_of_det_ne_zero m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrix_equiv_prod_fun ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := level_subgroup_of_matrix_and_polynomial _ (g1 x.1 x.2)
      refine ⟨matrix_equiv_prod_fun ℝ z, extend_matrix_subspace_le ℝ g2 ((Submodule.span ℝ _).comap (matrix_equiv_prod_fun ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [map_rational_box]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [exists_positive_trace_ratio, map_rational_box] at e
        rw [← w'.1.eq, show real_matrix_of_int (E ⊗ₖ E'ᵀ) = rational_box_approximation_of_definable_1 ℝ E ⊗ₖ (rational_box_approximation_of_definable_1 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          kronecker_mul_vec_matrix, ← e]
        exact kronecker_mul_vec_matrix Q Q' (rational_box_approximation_of_definable_1 ℝ x.1))
    fun x y => by rw [kronecker_mul_vec_matrix, tensor_coordinate_dot_product]; exact lift_compatibility_of_intertwining _ x.2 _ y.2
  have h_loc_9582 := hC _ _ ((norm_sq_mul_pow_le_sum_of_squares (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, real_matrix_of_int, ← matrix_extension_mul]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_loc_102 : (D : ℚ) • rational_box_approximation_of_definable_1 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • rational_box_approximation_of_definable_1 ℚ ((matrix_equiv_prod_fun ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_loc_102]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨rational_matrix_mem_subspace (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h_loc_9582 (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem special_linear_coefficient_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (analytic_compatibility : analytic_continuation_condition_5)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, PadicComplexValuation 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : GermExpressionBound g) b s N, s.IsSymm →
      RationalAndLocalMatrixData (rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ.1) b s) 𝔨 𝔪 → finite_index_span_condition 𝔪.toSubmodule N → lie_subspace_compatible 𝔨 T → Med_100 c (local_component_lifting T) → quotient_curve_label g r ∈ 𝔨.normalizer →
      finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨).toSubmodule (f N) ∧ finite_index_span_condition (analytic_composition_bound 𝔨) (f N) ∧ finite_index_span_condition (ana_101 𝔨) (f N) := by
  have hd : ConvexCoordinateChart g r R := convex_chart_of_exponential_bound hB hg hr₀ ((PolynomialMatrix_4.exp_bound_mono (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := id hd
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ : ConvexCoordinateChart g r (E 2 R₀) := convex_chart_of_exponential_bound hB hg hr₀ (PolynomialMatrix_4.exp_bound_mono (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := polynomial_matrix_criterion_2 g c hc R₀ hB hg hc'
  obtain ⟨c2, h_loc_20248, nor_101, h1⟩ := matrix_finiteness_holds (power_series_order_ideal g) c1 hc1 _ (hB.E 2) u1 u4
  rw [PolynomialMatrix_4.exp_iterate_add] at h_loc_20248
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have h_loc_7277 : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [PolynomialMatrix_4.le_exp_bound_of_le u4, h_loc_20248]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have h_le_7867 : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact PolynomialMatrix_4.le_succ_iterate_of_abs_le hB (PolynomialMatrix_4.abs_le_iterate.pow (PolynomialMatrix_4.abs_le_iterate.measure_singleton_eq_zero (by positivity) h_loc_7277) Le.exists_exponential_counting_parameters)
  have h_loc_9025 : E 5 (E 4 R₀) ≤ R := (PolynomialMatrix_4.exp_iterate_add 5 4 R₀).trans_le hR
  obtain ⟨tendsto_inv_pow_at_top_zero, exi_148, hr0⟩ := special_linear_dimension_bound s1 mul_vec_eq_zero_of_det_ne_zero (power_series_order_ideal g) (power_series_order_ideal g) hc3 _ R (hB.E 4) (PolynomialMatrix_4.up mem_subfield_of_algebraic_sequence) h_le_7867 h_loc_9025
  obtain ⟨r1, block_projection_1, hr1⟩ := special_linear_dimension_bound s1 mul_vec_eq_zero_of_det_ne_zero (power_series_order_ideal g) (Fin r) hc3 _ R (hB.E 4) (PolynomialMatrix_4.up triple_sub_one_mul_eq_zero) h_le_7867 h_loc_9025
  obtain ⟨pair_eq_code_of_equality, small_conjugates_bound, eq_zero_of_rat_mul_integral⟩ := exists_finite_index_block_bound m1 R hd (.inl rfl) top_matrix_span_bound top_matrix_span_bound
  obtain ⟨f1, coordinate_field_of_hypersurface_1, hf1⟩ := exists_finite_index_block_bound m1 R hd (q := ⊥) (.inl rfl) bot_le top_matrix_span_bound
  obtain ⟨f2, pf2, hf2⟩ := exists_finite_index_block_bound m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have com_109 := small_conjugates_bound.comp (finite_matrix_bound_of_card_le R (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))
  have shifted_commutator_sandwich_eq_zero := coordinate_field_of_hypersurface_1.comp (finite_matrix_bound_of_card_le R (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))
  have n0 := PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g))
  refine ⟨_, PadicComplexValuation.mono (((exi_148.comp ((PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g × power_series_order_ideal g))).mul
      ((n0.mul ((n0.mul ((PadicComplexValuation.const R 1).mul com_109)).mul (PadicComplexValuation.const R 1))).mul com_109))).add
    (block_projection_1.comp ((PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g × Fin r))).mul ((n0.mul ((PadicComplexValuation.const R 1).mul shifted_commutator_sandwich_eq_zero)).mul shifted_commutator_sandwich_eq_zero)))).add
    (pf2.comp (finite_matrix_bound_of_card_le R (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))))), fun 𝔨 𝔪 T γ b s N hs exists_alg_equiv_of_fixed_values hm hN hr hw => ?_⟩
  have hγ := ((exists_square_decomposition_of_quartic g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := analytic_compatibility g r T hN.1
  obtain ⟨t1, -, -, integral_base_of_positive_level⟩ := a3 𝔨 hp hw
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := (a2 _ _ _ t1).2.1 (integral_base_of_positive_level hN).1
  have wei_121 := (h4 _ hr).1
  have tez_100 := (mul_vec_eq_zero_of_det_ne_zero _ Unit c1 _ _ hc1 wei_121).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have twm_100 := (mul_vec_eq_zero_of_det_ne_zero _ Unit c2 _ _ nor_101 (h1 _ _ wei_121).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have analytic_tensor_entry := (mul_vec_eq_zero_of_det_ne_zero (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := block_normal_form_of_finite_span hm
  have ist_101 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have derivation_coordinate_eq_sum := SymplecticGroup.mem_iff'.1 γ.2
  have deriv_eq_sub_base_value := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : rational_box_approximation_of_definable_1 ℚ γ⁻¹.1 = (exists_derivation_over_algebraic_extension γ.1)⁻¹ := (inverse_matrix_mul_self γ).symm
  refine ⟨finite_index_span_condition_mono (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | rational_box_approximation_of_definable_1 ℚ z ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ pair_eq_code_of_equality (analytic_growth_bound_of_local_estimates (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) N)} _
      tez_100 twm_100 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    finite_index_span_condition_mono (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | rational_box_approximation_of_definable_1 ℚ z ∈ analytic_composition_bound 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (analytic_growth_bound_of_local_estimates (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) N)} _
      tez_100 analytic_tensor_entry (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), finite_index_span_condition_mono (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (exists_alg_equiv_of_fixed_values _).1 ((lie_membership_iff m1 hp).1 hx)
    rw [common_denominator_conjugate dot_product_singleton_words hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (eq_zero_of_rat_mul_integral _ _ e) (mulRightLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∘ₗ relation_witness_weight ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_submodule_iff_exists m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (exists_derivation_over_algebraic_extension γ.1)⁻¹ * relation_witness_weight ℚ _ * exists_derivation_over_algebraic_extension γ.1
      rw [witness_weight_eq, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
      obtain ⟨v', S', evr_100, -⟩ := adjoin_generator_comparison m1 dot_product_singleton_words hγ b hs hp exists_alg_equiv_of_fixed_values (e1.symm ▸ hB'.1 :)
      have e2 : rational_box_approximation_of_definable_1 ℚ (γ⁻¹.1 * relation_witness_weight ℤ B * γ.1) = (exists_derivation_over_algebraic_extension γ.1)⁻¹ * relation_witness_weight ℚ (rational_box_approximation_of_definable_1 ℚ B) * exists_derivation_over_algebraic_extension γ.1 := by
        rw [matrix_extension_mul, matrix_extension_mul, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, witness_weight_eq]
        exact (lie_membership_iff m1 hp).2 (eventually_filtration_succ_eq m1 hp hw evr_100).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, ist_101, Matrix.mul_one, ← Matrix.mul_assoc, ist_101, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) derivation_coordinate_eq_sum deriv_eq_sub_base_value]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact abs_trace_transpose_mul_le (abs_mul_entry_le_2 (abs_mul_entry_le_2 abs_symplectic_entry_le_one_1 hx.2) abs_symplectic_entry_le_one_1) hy.2
  · refine ⟨_, (count_le_succ_height_mul_pi g _ _ n1).1 _ (real_matrix_mem_base_change hx), ?_⟩
    have e1 : (finite_type_of_open_fiber_point (local_component_lifting T))⁻¹ = -(complex_of_rooted_direction_system (local_component_lifting T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [finite_type_of_open_fiber_point, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (complex_of_rooted_direction_system _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, finite_type_of_open_fiber_point, map_symplectic_matrix_2]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (exists_alg_equiv_of_fixed_values _).1 ((mem_coordinate_subspace_iff m1).1 hx)
    rw [affine_matrix_action_formula dot_product_singleton_words hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∘ₗ relation_term_family ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_submodule_iff_exists m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, lie_block_vector_projection, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
      obtain ⟨v', S', evr_100, -, blm_100⟩ := adjoin_generator_comparison m1 dot_product_singleton_words hγ b hs hp exists_alg_equiv_of_fixed_values (e1.symm ▸ hB'.1 :)
      have e2 : rational_box_approximation_of_definable_1 ℚ (γ⁻¹.1 * relation_term_family ℤ B) = (exists_derivation_over_algebraic_extension γ.1)⁻¹ * relation_term_family ℚ (rational_box_approximation_of_definable_1 ℚ B) := by rw [matrix_extension_mul, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, lie_block_vector_projection, ← (blm_100 rfl rfl).1]
        exact (eventually_filtration_succ_eq m1 hp hw evr_100).2.1
      · rw [← Matrix.mul_assoc, ist_101, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, derivation_coordinate_eq_sum]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact abs_trace_transpose_mul_le (abs_mul_entry_le_2 abs_symplectic_entry_le_one_1 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (power_growth_estimate_of_le_pow x hx).1, ?_⟩
    rw [finite_type_of_open_fiber_point, map_symplectic_matrix_2, rational_box_approximation_of_definable_1, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (exists_alg_equiv_of_fixed_values _).1 ((mem_iff_zero_block_mem m1).1 hx)
    rw [affine_matrix_action_formula dot_product_singleton_words hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, pairing_eq_zero_of_orthogonal, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (lie_block_lower_projection 0 0 0 x).symm (push (hf2 _ _ e) (lower_block_projection_1 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_submodule_iff_exists m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
    obtain ⟨v', S', evr_100, -, blm_100⟩ := adjoin_generator_comparison m1 dot_product_singleton_words hγ b hs hp exists_alg_equiv_of_fixed_values (e1.symm ▸ hB'.1 :)
    refine ⟨?_, lower_block_projection_1 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, lie_block_lower_projection, ← (blm_100 rfl rfl).2 rfl]
    exact (eventually_filtration_succ_eq m1 hp hw evr_100).2.2
theorem analytic_continuation_of_lie_action (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (g r : ℕ)
    (R : ℕ) (hd : ConvexCoordinateChart g r R) : ∃ f, PadicComplexValuation 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : GermExpressionBound (g + r)) N, laurent_series_compatible γ → RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔥 𝔪 → finite_index_span_condition 𝔪.toSubmodule N → SmallRangeSequence 𝔥 T →
      ∃ (z : ℤ) (v : is_projective_tensor_power g r ℤ) (S : IteratedIdealBounds r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ bounded_aeval_of_common_denominator (z : ℚ) 0 (rational_box_approximation_of_definable_1 ℚ v) (rational_box_approximation_of_definable_1 ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := id hd
  obtain ⟨f, pf, hf⟩ := exists_finite_index_block_bound m1 R hd (q := ⊥) (.inr rfl) bot_le top_matrix_span_bound
  refine ⟨_, PadicComplexValuation.mono ((pf.comp (finite_matrix_bound_of_card_le R (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))).add (PadicComplexValuation.const R 1)), fun 𝔥 𝔪 T γ N hγ exists_alg_equiv_of_fixed_values hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(parameters_eq_of_evaluation_eq _ 0 _ 0 (rational_box_approximation_of_definable_1 ℚ 0) 0 (rational_box_approximation_of_definable_1 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (int_matrix_cast ℚ).map_zero, (int_matrix_cast ℚ).map_zero⟩, denominator_at_zero m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := cover_bound_action dot_product_singleton_words hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := analytic_compatibility g r T hA.1
  have bracket_quadratic_form_le := group_condition_of_symmetric dot_product_singleton_words (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition bracket_quadratic_form_le) 𝔥
  obtain ⟨v, S, h3, -⟩ := adjoin_generator_comparison m1 dot_product_singleton_words (one_mem _) v₀ h1 hA.2.1 c1 (((core_condition_22 g r).2.2 _ ((number_field_polynomial_data_2 g r T hA.1).2.2.2 _ bracket_quadratic_form_le).1).2.1 𝔨
    ((((linear_independence_eq g r _ bracket_quadratic_form_le).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, exists_alg_equiv_of_fixed_values, e, affine_matrix_action_formula dot_product_singleton_words h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (block_normal_form_of_finite_span hm)) (entryLinearMap ℚ ℚ (spe_100 g r (.inr (.inr ⟨0, hr⟩))) (spe_100 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
      obtain ⟨v, S, evr_100, blm_100, -⟩ := adjoin_generator_comparison m1 dot_product_singleton_words h0 b hs hA.2.1 (e ▸ exists_alg_equiv_of_fixed_values) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at evr_100 blm_100
      rw [← e, e1, inverse_matrix_mul_self, exists_derivation_over_algebraic_extension, exists_derivation_over_algebraic_extension, ← matrix_extension_mul, ← matrix_extension_mul] at blm_100
      have t1 := (diagonal_entry_eq_const t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, relation_term_family ℤ (γ⁻¹.1 * B * γ.1), lower_block_projection_1 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (lie_block_vector_projection t 0 v S).symm.trans (congrArg (relation_term_family ℚ) blm_100), (lie_block_lower_projection t 0 v S).symm.trans (congrArg (lower_block_projection_1 ℚ) blm_100)] at evr_100
      exact evr_100) _ ⟨h3, (mem_submodule_iff_exists m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((diagonal_entry_eq_const _ _ _ _ _).symm.trans h4)
def matrix_growth_condition (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → lie_subspace_compatible 𝔩 T → PolynomialExpressionBound 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (h_arg_6425 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_arg_6425 𝔩 ∧ quotient_curve_label g r ∈ h_arg_6425.normalizer ∧
    (SmallRangeSequence 𝔩 T → quotient_curve_label g r ∈ h_arg_6425) ∧ finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425).toSubmodule ((N + 2) ^ e) ∧ finite_index_span_condition (analytic_composition_bound h_arg_6425) ((N + 2) ^ e) ∧
    finite_index_span_condition (ana_101 h_arg_6425) ((N + 2) ^ e)
theorem matrix_bound_of_analytic_compatibility (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ContainsSpecialLinear_1 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ matrix_growth_condition g r c e := by
  have hd : ConvexCoordinateChart g r R := convex_chart_of_exponential_bound hB hg hr₀ ((PolynomialMatrix_4.exp_bound_mono (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := id hd
  obtain ⟨sum_range_mul_projector, pp, hp⟩ := special_linear_coefficient_bound l1 exists_square_decomposition_of_quartic count_le_succ_height_mul_pi s1 mul_vec_eq_zero_of_det_ne_zero m1 dot_product_singleton_words analytic_compatibility g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, coordinate_field_of_hypersurface_1, hf1⟩ := analytic_continuation_of_lie_action m1 dot_product_singleton_words number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (core_condition_22 g r).2.1
  obtain ⟨fn, exists_factorial_unit_bound, hn⟩ := normalizer_block_normal_form (power_series_order_ideal (g + r)) R valuation_bound_of_zero_free_polydisc derivation_six_eq_zero
  obtain ⟨group_action_of_lie_data, pi, hi⟩ := exists_uniform_finite_index_bound m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (PadicComplexValuation.analytic_at_matrix_of R).add (pi.comp exists_factorial_unit_bound)
  have scaled_corrections_mem_valuation_subring := (PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g × Fin r))).mul ((finite_matrix_bound_of_card_le R (power_series_order_ideal g × Fin r)).comp (pp.comp P0))
  have BinaryPolynomial_1 := (PadicComplexValuation.const R (Fintype.card (Fin r × Fin r))).mul ((finite_matrix_bound_of_card_le R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g))
  obtain ⟨e, lie_bracket_eq_zero_of_ne, he⟩ := (((PadicComplexValuation.const R 2).mul ((coordinate_field_of_hypersurface_1.comp P0).pow 2)).mul ((((PadicComplexValuation.const R 1).add scaled_corrections_mem_valuation_subring).add BinaryPolynomial_1).add
    (n0.mul (n0.mul (((PadicComplexValuation.const R 1).add scaled_corrections_mem_valuation_subring).mul scaled_corrections_mem_valuation_subring))))).add pp
  refine ⟨e, lie_bracket_eq_zero_of_ne.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, exists_alg_equiv_of_fixed_values, hm⟩ := exists_conjugate_finite_index_submodule exists_square_decomposition_of_quartic hS
  have q_ne_gamma := ((dot_product_singleton_words g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := cover_bound_action dot_product_singleton_words hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 b s) 𝔨 𝔥 → RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔥 𝔫 → finite_index_span_condition 𝔫.toSubmodule M →
      lie_subspace_compatible 𝔥 T → quotient_curve_label g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((transpose_bilinear_operation b₀ (exists_derivation_over_algebraic_extension γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := local_matrix_data_trans c1 c2
      rwa [eγ, (((dot_product_singleton_words g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((lie_subspace_compatibility_transfer_1 dot_product_singleton_words linear_independence_eq hs c1 hT.1).1 h2)
      ((symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ : ∃ 𝔥 𝔫, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔥 𝔫 ∧ finite_index_span_condition 𝔫.toSubmodule (N + group_action_of_lie_data (fn N)) ∧ SmallRangeSequence 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (SmallRangeSequence 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : SmallRangeSequence 𝔩 T
    · exact ⟨𝔩, 𝔪, exists_alg_equiv_of_fixed_values, finite_index_span_condition_mono hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, le_one_sub_inv_mul, -⟩ := (core_condition_22 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (normalizer_inter_integral_realization (is_unit_det_of_group_condition q_ne_gamma) exists_alg_equiv_of_fixed_values A) ?_,
      finite_index_span_condition_mono (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((le_one_sub_inv_mul 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition q_ne_gamma) 𝔭
    obtain ⟨h_loc_10035, integer_ring_criterion_of_saturation⟩ := exists_rational_local_matrix_data (is_unit_det_of_group_condition q_ne_gamma) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((linear_independence_eq g r _ q_ne_gamma).2.2.2 _ _ curve_point_vanishing_of_fiber_hypotheses).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((curve_point_vanishing_of_fiber_hypotheses A).1 h)),
      fun h => (hp1 _).2 (((((linear_independence_eq g r _ (linear_independence_eq g r _ q_ne_gamma).1).2.2.2 _ _ (rational_and_local_matrix_data_symm (is_unit_det_of_group_condition q_ne_gamma) integer_ring_criterion_of_saturation)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((integer_ring_criterion_of_saturation A).2 h))⟩
  obtain ⟨z, v, S, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have unit_equation_ratio_height_le : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • rational_box_approximation_of_definable_1 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, eval_sum_smul_basis⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • rational_box_approximation_of_definable_1 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := eval_sum_smul_basis ▸ ((exists_specialization_decomposition m1 (g2.2.1 _ determinant_product_equations_of_fintype)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := exists_rational_local_matrix_data (is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) v0 hs0)) 𝔥
  have tez_100 : quotient_curve_label g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ determinant_product_equations_of_fintype
    rw [smul_bounded_aeval _ _ _ _ _ m1, inv_mul_cancel₀ unit_equation_ratio_height_le, smul_zero] at this
    rwa [c1, inv_eq_eval_double dot_product_singleton_words v0 hs0, ev, eval_sum_smul_basis, smul_inv_smul₀ two_ne_zero]
  have A1 := (lie_subspace_compatibility_transfer_1 dot_product_singleton_words linear_independence_eq hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := analytic_compatibility g r _ A1.1
  obtain ⟨t1, -, matrix_submodule_bound_combined, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer tez_100)
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence⟩ := (a2 _ _ _ t1).1.1 (matrix_submodule_bound_combined tez_100 ▸ A1 :)
  obtain ⟨-, coordinate_neighborhood_of_valuation, span_mul_mono⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((core_condition_22 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer tez_100)
  rw [(symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT.1 _ hs0.neg).2.1] at u1
  rw [(symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT.1 _ hs0.neg).2.2] at mem_subfield_of_algebraic_sequence
  obtain ⟨b, evr_100, blm_100⟩ := modular_transition coordinate_neighborhood_of_valuation u1
  obtain ⟨d, exists_valuation_witnesses⟩ : ∃ d, elliptic_quotient_parameter T = rational_matrix_to_real v0 + rational_matrix_to_real (rational_box_approximation_of_definable_1 ℚ b) + d := ⟨elliptic_quotient_parameter T - _, (add_sub_cancel _ _).symm⟩
  have d1 : elliptic_quotient_parameter T + exists_positive_trace_ratio (-v0) - rational_matrix_to_real (rational_box_approximation_of_definable_1 ℚ b) = d := by rw [exists_valuation_witnesses, rational_matrix_map_eq, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((elliptic_quotient_parameter T + exists_positive_trace_ratio (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (blm_100 i j)
  have d3 : (is_semisimple_ad_of_commuting T).map re - (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (v0 + rational_box_approximation_of_definable_1 ℚ b)) d - exists_positive_trace_ratio (s0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v0 (rational_box_approximation_of_definable_1 ℚ b)) ∈ extend_matrix_subspace ℝ (ana_101 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (real_part_smul_mem_extended_subspace mem_subfield_of_algebraic_sequence 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (bilinear_operation_mem_real_extension t1.2.2.2 _ (real_matrix_mem_base_change evr_100) d (d1 ▸ Submodule.sub_mem _ u1 (real_matrix_mem_base_change evr_100)))))
    rw [one_smul, show ∀ y : IteratedIdealBounds r ℝ, (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum y).map re = (is_semisimple_ad_of_commuting T).map re + y from fun _ => rfl, exists_valuation_witnesses]
    simp only [rational_matrix_map_eq, map_add, map_neg, real_matrix_map_smul, bilinear_operation_map, Rat.cast_inv, Rat.cast_ofNat]
    simp only [block_sum_eq_reindex_1, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, bilinear_self_eq_zero]
    module
  obtain ⟨l, shifted_commutator_sandwich_eq_zero, mul_106⟩ := modular_transition span_mul_mono d3
  obtain ⟨v1, height_aeval_le⟩ : ∃ v1, v1 = v0 + rational_box_approximation_of_definable_1 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, finite_list_principle⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v0 (rational_box_approximation_of_definable_1 ℚ b) + rational_box_approximation_of_definable_1 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := finite_list_principle ▸ (hs0.add ((transpose_bilinear_operation _ _ m1).smul _)).add (t1.2.1 _ shifted_commutator_sandwich_eq_zero)
  have twm_100 : rel_index_bound_and_finite_cover 1 v1 s1 * quotient_curve_label g r * (rel_index_bound_and_finite_cover 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (denominator_mem_bounded_indices m1 tez_100 evr_100 (Submodule.smul_mem _ (2 : ℚ) shifted_commutator_sandwich_eq_zero))
    rw [affine_matrix_action_formula dot_product_singleton_words (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [inv_eq_eval_double dot_product_singleton_words v1 hs1, height_aeval_le, finite_list_principle]
    convert this using 2 <;> module
  have bracket_quadratic_form_le : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, exists_uniform_adjoint_residual_bound⟩ : ∃ V, int_matrix_cast ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, bracket_quadratic_form_le, height_aeval_le, ev]
    show _ • rational_box_approximation_of_definable_1 ℚ v + _ • rational_box_approximation_of_definable_1 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, int_matrix_cast ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, rational_approximation_pair_bound, bracket_quadratic_form_le, finite_list_principle, eval_sum_smul_basis, ev, block_sum_eq_reindex_1 (_ • _), map_smul,
      LinearMap.smul_apply, ← block_sum_eq_reindex_1]
    show _ • rational_box_approximation_of_definable_1 ℚ S + _ + _ • rational_box_approximation_of_definable_1 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (power_series_order_ideal g × Fin r) * analytic_growth_bound_of_local_estimates (power_series_order_ideal g × Fin r) (sum_range_mul_projector (N + group_action_of_lie_data (fn N))) = FreeGradedGenerators at he d2
  generalize Fintype.card (Fin r × Fin r) * analytic_growth_bound_of_local_estimates (Fin r × Fin r) (sum_range_mul_projector (N + group_action_of_lie_data (fn N))) = M2 at he mul_106
  have x1 : ∀ i j, |exists_positive_trace_ratio v1 i j| ≤ 1 + FreeGradedGenerators := fun i j => by
    have : exists_positive_trace_ratio v1 i j = elliptic_quotient_parameter T i j - d i j := by rw [exists_valuation_witnesses, height_aeval_le, rational_matrix_map_eq, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have deformed_anticommutator : ∀ i j, |exists_positive_trace_ratio s1 i j| ≤ (1 + FreeGradedGenerators + M2 + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * ((1 + FreeGradedGenerators) * FreeGradedGenerators)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (mul_106 i j)
    have h2 := abs_le.1 (matrix_product_entry_bound x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : exists_positive_trace_ratio s1 i j = exists_positive_trace_ratio (s0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v0 (rational_box_approximation_of_definable_1 ℚ b)) i j + l i j := by rw [finite_list_principle]; simp [exists_positive_trace_ratio]
    simp only [← height_aeval_le, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [FreeGradedGenerators.cast_nonneg (α := ℝ)]
  have frame_residual : ∀ Y ≤ 1 + FreeGradedGenerators + M2 + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * ((1 + FreeGradedGenerators) * FreeGradedGenerators)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left map_zeta_ratio_inv_action 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) v1 hs1)
  obtain ⟨h_arg_6425, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_rational_local_matrix_data hu 𝔩
  have analytic_tensor_entry := (normalizer_inter_integral_realization hu curve_point_vanishing_of_fiber_hypotheses _).2 (lift_compatibility_of_intertwining twm_100)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := par h_arg_6425 𝔩 𝔪 v1 s1 N hs1 curve_point_vanishing_of_fiber_hypotheses exists_alg_equiv_of_fixed_values hm hN analytic_tensor_entry
  have distinguished_value_2 := (Nat.le_add_left _ _).trans he
  have definable_formula_exists_arrays := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 definable_formula_exists_arrays exists_uniform_adjoint_residual_bound is frame_residual
  have auxiliary_polynomial_substitution_1 : (int_matrix_cast ℚ W)ᵀ = int_matrix_cast ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, h_arg_6425, q0, (mul_one q).ge.trans (frame_residual 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun auxiliary_polynomial_substitution_1 i) j),
    fun i j => (entry_le_of_scaled_matrix (Y := 1 + FreeGradedGenerators) exists_uniform_adjoint_residual_bound (by exact_mod_cast x1) i j).trans (by exact_mod_cast frame_residual _ (by omega)),
    fun i j => (entry_le_of_scaled_matrix is deformed_anticommutator i j).trans (by exact_mod_cast frame_residual _ le_rfl), ?_, analytic_tensor_entry, fun h => (curve_point_vanishing_of_fiber_hypotheses _).2 (level_subgroup_of_matrix_and_polynomial h twm_100),
    finite_index_span_condition_mono mixed_anticommutator_eq_scaled_delta distinguished_value_2, finite_index_span_condition_mono y2 distinguished_value_2, finite_index_span_condition_mono h_le_4472 distinguished_value_2⟩
  rw [← inv_smul_smul₀ definable_formula_exists_arrays v1, ← inv_smul_smul₀ definable_formula_exists_arrays s1, ← exists_uniform_adjoint_residual_bound, ← is] at curve_point_vanishing_of_fiber_hypotheses
  exact curve_point_vanishing_of_fiber_hypotheses
theorem uniform_indicator_bound (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (g r R : ℕ) (d1 : Fintype.card (power_series_order_ideal g) ≤ R) : ∃ f, PadicComplexValuation 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : is_projective_tensor_power g r ℚ)
    (W : IteratedIdealBounds r ℚ), IndicatorDecomposition 𝔥 B L → 0 < q → q ≤ X → rational_matrix_size_bound X V → rational_matrix_size_bound X W → W.IsSymm →
      RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → finite_index_span_condition 𝔥.toSubmodule X → finite_index_span_condition B X → finite_index_span_condition L X →
      finite_index_span_condition 𝔨.toSubmodule (f X) := by
  have n0 := PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g))
  have ite_101 := (PadicComplexValuation.analytic_at_matrix_of R).mul (PadicComplexValuation.analytic_at_matrix_of R)
  have ite_102 := (PadicComplexValuation.const R 2).mul (PadicComplexValuation.analytic_at_matrix_of R)
  have fou_104 := fun {j f} (h : PadicComplexValuation j R f) => (PadicComplexValuation.const R 2).mul ((n0.pow 2).mul ((PadicComplexValuation.analytic_at_matrix_of R).mul h))
  have P := (((((ite_102.mul (PadicComplexValuation.analytic_at_matrix_of R)).mul (PadicComplexValuation.analytic_at_matrix_of R)).add (ite_102.mul (n0.mul ite_101))).add (ite_102.mul (fou_104 (PadicComplexValuation.analytic_at_matrix_of R)))).add (fou_104 (n0.mul ite_101))).add
    (ite_102.mul ite_102)
  refine ⟨_, (P.add (n0.mul (P.mul (PadicComplexValuation.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 bracket_quadratic_form_le hV hW hs exists_alg_equiv_of_fixed_values s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have definable_formula_exists_arrays := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := q0.trans_le bracket_quadratic_form_le
  beta_reduce
  generalize int_109 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | rational_matrix_size_bound (Z + Fintype.card (power_series_order_ideal g) * (Z * 1)) A}
  let Φ := lie_expression_transform (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ assemble_block_linear_map ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, rational_matrix_size_bound X a → rational_matrix_size_bound X v → rational_matrix_size_bound X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v wed_100 S hS ia exists_uniform_adjoint_residual_bound is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((exists_alg_equiv_of_fixed_values _).1 ((hm _).2 ⟨k, hε, a, ha, v, wed_100, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = bounded_aeval_of_common_denominator ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • bilinear_operation_bound V v - bilinear_operation_bound V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (common_denominator_conjugate dot_product_singleton_words (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [smul_bounded_aeval _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, block_sum_eq_reindex_1, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have evr_100 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have blm_100 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have def_100 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have par_102 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have auxiliary_height_bound : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) par_102
    have is_integrally_closed_mv_polynomial_fin := rational_matrix_size_bound.mul (m := power_series_order_ideal g) ia hV
    rw [e]
    exact block_matrix_height_bound (by omega) ((ia.smul _).mono (by omega))
      (((((exists_uniform_adjoint_residual_bound.smul _).mono evr_100).fg_adjoin_and_is_transcendence_basis ((is_integrally_closed_mv_polynomial_fin.smul _).mono (def_100 _))).add ((hV.smul _).mono auxiliary_height_bound)).mono (by omega))
      ((((((is.smul _).mono evr_100).add (((bilinear_operation_height_bound hV exists_uniform_adjoint_residual_bound).smul _).mono (def_100 _))).fg_adjoin_and_is_transcendence_basis (bilinear_operation_height_bound hV is_integrally_closed_mv_polynomial_fin)).add
        ((hW.smul _).mono par_102)).mono (by omega))
  rw [← conjugation_inverse_cancel hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, wed_100, S, hS, e⟩ := (hm _).1 ((exists_alg_equiv_of_fixed_values _).2 hA)
  have com_109 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrix_condition_zero matrix_condition_zero matrix_condition_zero)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => com_109 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrix_condition_zero matrix_condition_zero) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => com_109 0 𝔥.zero_mem _ h2 0 L.zero_mem matrix_condition_zero ⟨Z, h1, rfl⟩ matrix_condition_zero) v wed_100)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => com_109 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrix_condition_zero matrix_condition_zero ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem exists_bounded_submodule_witness (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (power_series_order_ideal g) ≤ R) (ms : ∃ e, Le 55 R e ∧ matrix_growth_condition g r c e) :
    ∃ f, PadicComplexValuation 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → PolynomialExpressionBound 𝔩 N → lie_subspace_compatible 𝔩 T → (SmallRangeSequence 𝔩 T → finite_index_span_condition 𝔩.toSubmodule (f N)) ∧
      ∃ h_arg_6425 : Lie (g + r), finite_index_span_condition h_arg_6425.toSubmodule (f N) ∧ h_arg_6425 ≤ 𝔩 ∧ lie_subspace_compatible h_arg_6425 T ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T = analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧
        ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425 := by
  obtain ⟨e, lie_bracket_eq_zero_of_ne, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := uniform_indicator_bound m1 dot_product_singleton_words g r R d1
  refine ⟨_, (pf.comp ⟨e, lie_bracket_eq_zero_of_ne, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, bracket_quadratic_form_le, hs, wed_100, hs', exists_alg_equiv_of_fixed_values, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have exists_coordinate_slice_degree_lt_three := group_condition_of_symmetric dot_product_singleton_words (one_mem _) ((q : ℚ)⁻¹ • rational_box_approximation_of_definable_1 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three
  obtain ⟨pq', valuation_extension_of_approximation, -, abv_100⟩ := linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three
  have n1 := (((linear_independence_eq g r _ pq').2.2.2 _ _ (rational_and_local_matrix_data_symm hu exists_alg_equiv_of_fixed_values)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := analytic_compatibility g r _ n1.1
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨power_growth_estimate_of_le_pow, tez_100, -⟩ := integral_base_of_positive_level n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 bracket_quadratic_form_le ⟨v, by exact_mod_cast wed_100, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨h_arg_6425, c2⟩ := exists_local_matrix_data_1 hu (mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨) (analytic_composition_bound 𝔨) (ana_101 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have twm_100 := ((a3 _ power_growth_estimate_of_le_pow.2.1 (curve_label_mem_normalizer m1 t1 false)).2.2.2 power_growth_estimate_of_le_pow).2.1
  rw [e0, e1, e2, ← tez_100] at twm_100
  have evr_100 := (abv_100 _ _ c2).2.2 _ n1.1
  have blm_100 := ((abv_100 _ _ exists_alg_equiv_of_fixed_values).2.2 _ n1.1).2.2.1
  rw [upper_half_plane_action_inv_cancel exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq exists_coordinate_slice_degree_lt_three hT.1] at evr_100 blm_100
  refine ⟨fun h => key true 𝔩 (matrix_submodule_bound_combined (hA h) ▸ exists_alg_equiv_of_fixed_values :), h_arg_6425, key false h_arg_6425 c2, (lie_inclusion_iff hu c2 exists_alg_equiv_of_fixed_values).1 t2, evr_100.1 power_growth_estimate_of_le_pow,
    by rw [← evr_100.2.2.1, twm_100, blm_100], fun 𝔲 h => (lie_inclusion_iff hu (valuation_extension_of_approximation 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (mem_iff_zero_block_mem m1).2 ((lie_inclusion_iff hu (valuation_extension_of_approximation 𝔲) exists_alg_equiv_of_fixed_values).2 h hA), rfl⟩
theorem analytic_submodule_compatibility (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1)
    (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) : lie_submodule_uniform_exponent_bound := fun g r _ hc R₀ hB hg hr hc' =>
  (matrix_bound_of_analytic_compatibility l1 exists_square_decomposition_of_quartic count_le_succ_height_mul_pi s1 mul_vec_eq_zero_of_det_ne_zero m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨PolynomialMatrix_4.con_101 hB h.1.mono, h.2⟩
theorem matrix_submodule_of_analytic_compatibility (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) : quartic_theta_matrix_submodule_condition := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : ConvexCoordinateChart g r (E 9 R₀) := convex_chart_of_exponential_bound hB hg hr (PolynomialMatrix_4.exp_bound_mono (by decide) _)
  obtain ⟨f, pf, hf⟩ := exists_bounded_submodule_witness exists_square_decomposition_of_quartic m1 dot_product_singleton_words number_field_polynomial_data_2 linear_independence_eq analytic_compatibility g r _ hd.1
    (matrix_bound_of_analytic_compatibility l1 exists_square_decomposition_of_quartic count_le_succ_height_mul_pi s1 mul_vec_eq_zero_of_det_ne_zero m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, lie_bracket_eq_zero_of_ne, he⟩ := (finite_matrix_bound_of_card_le _ (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, PolynomialMatrix_4.con_101 hB (lie_bracket_eq_zero_of_ne.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := exists_dual_coordinate_expansion ((hf 𝔥 T N hT hS (((core_condition_22 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (analytic_growth_bound_of_local_estimates (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : upper_half_plane_relation (g + r) ℤ, toC (exists_derivation_over_algebraic_extension B) = rational_box_approximation_of_definable_1 ℂ B := map_rational_box ℂ
  have shifted_commutator_sandwich_eq_zero : Submodule.span ℂ (Set.range fun k => rational_box_approximation_of_definable_1 ℂ (h k)) ≤ exists_uniform_bound_of_small_sq_integral 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have mul_106 : ∀ Y, (∀ k, matrix_equiv_prod_fun ℂ (rational_box_approximation_of_definable_1 ℂ (l k)) ⬝ᵥ matrix_equiv_prod_fun ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => rational_box_approximation_of_definable_1 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => mul_106 Y ((h4 ℂ Y).1 hY)) shifted_commutator_sandwich_eq_zero, fun Y => ⟨fun hY k => (tensor_coordinate_dot_product _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => shifted_commutator_sandwich_eq_zero (mul_106 Y fun k => (tensor_coordinate_dot_product _ _).trans (hY k))⟩⟩
end is_admissible_matrix.period_coordinate_list
