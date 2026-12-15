import P.DifferentialGeneratingSystem_M86378
import P.ExistsNsmulMemLatticeSpan_M11612
import P.IntegralMatrixHypotheses_M07660

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A RankedValueSpace RankedValueSpace.K RankedValueSpace.A Complex
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials WeightedPullbackData permutation_support_condition)
variable {p : ℕ}

def witt_linear_map (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem eq_zero_of_witt_linear_map_eq_zero (e : Loc p) : Function.Injective (witt_linear_map e) := Subtype.val_injective.comp (loc_embedding_injective e)
theorem witt_linear_map_equivariant (e : Loc p) (w) : witt_linear_map e (e.valuation_ring_endomorphism w) = e.v.σ (witt_linear_map e w) := e.hK.1 w.1
theorem witt_linear_map_mem (e : Loc p) (w) : witt_linear_map e w ∈ e.w.V := (e.ι w).2
theorem paired_splitting_comparison (k : local_lifts_and_unit_condition) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : InvariantTensorStabilizer), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (witt_linear_map e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, witt_linear_map e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := projective_realization_bound fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem map_unit_word {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (exi_103 u w) = (exi_103 (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [exi_103, map_prod, map_zpow]
theorem map_weighted_sum_of_fixed {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (exi_103 u w) = exi_103 u w := by
  rw [map_unit_word, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem map_weight_diagonal {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : WeightedLieBasis n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (exists_uniform_fixed_space_bounds H u).map φ = exists_uniform_fixed_space_bounds H fun k => Units.map φ (u k) := by simp only [exists_uniform_fixed_space_bounds, diagonal_map (map_zero φ), map_unit_word]
theorem ad_sq_sub_two_i_smul_ad_eq_zero (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem factorial_mem_prime_of_log_norm_bound (w : automorphic_norm_condition_1) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.valuation_ring_endomorphism u = u ∧ c = witt_linear_map e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, homogeneous_relation_matrix, -⟩ := exists_nonarchimedean_approximation w e
  have k : ∀ a : e.W, witt_linear_map e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), witt_linear_map e a = witt_linear_map e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => homogeneous_relation_matrix.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (is_unit_of_not_dvd pa homogeneous_relation_matrix f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = witt_linear_map e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, eq_zero_of_witt_linear_map_eq_zero e (mul_right_cancel₀ (zpow_ne_zero (-j) (ad_sq_sub_two_i_smul_ad_eq_zero e)) ?_), f⟩
  rw [witt_linear_map_equivariant, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem eigenvalue_valuation_eq_of_integral_left_mul (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (witt_linear_map e u * p ^ k) = e.w.V.valuation p ^ k ∧ (witt_linear_map e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (witt_linear_map e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (witt_linear_map e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (ad_sq_sub_two_i_smul_ad_eq_zero e)) e.w.lt]⟩
theorem denominator_eq_one_of_valuation (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((eigenvalue_valuation_eq_of_integral_left_mul e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {τ : transform_compatible D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : complex_coordinate_condition D.n ℂ}
theorem matrix_mul_entry_mem {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem mul_vec_entry_mem {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem pullback_separates_levels {d} (k : WeightedPullbackData D D d τ) : SeparatingLevelCoordinates D.L D.L (intermediate_field_of_polynomial_hypotheses τ) := local_bounds_iff_integral_multiple.2 (B.map_ad_intertwining (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure RationalBoxApproximation : Prop where
  w : automorphic_norm_condition_1
  d : PadicComplexRealization D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : transform_compatible D.n e.W, bounded_weighted_family_estimate e P = e.P₀ ∧ bounded_weighted_family_estimate e P' = e.P₀⁻¹
variable (e τ ν u) in
def ideal_tuple_condition : Prop := (∀ k, e.valuation_ring_endomorphism (u k) = u k) ∧
  intermediate_field_of_polynomial_hypotheses τ * e.P₀ = e.P₀ * diagonal fun j => witt_linear_map e.toLoc (exi_103 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem tendsto_padic_of_pow_dvd_sub {u : Fin e.l → e.Wˣ} (h : ∀ k, e.valuation_ring_endomorphism (u k) = u k) : exists_uniform_fixed_space_bounds e.H u ∈ measure_coordinate_condition e :=
  ⟨binary_lie_comparison_property.unit_parameter_mem_torus u, (map_weight_diagonal _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem ideal_tuple_condition.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : matrix_pair_compatible_1 e.H e.H₀ (bounded_weighted_family_estimate e F * e.P₀) V) (i : IsUnit e.P₀) (g : ideal_tuple_condition e τ ν u) (g' : ideal_tuple_condition e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ measure_coordinate_condition e, (p : ℂ) ^ (2 * N) • (bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses (τ * e.δ ^ N)) = bounded_weighted_family_estimate e (t * integral_exponent_matrix p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, tendsto_padic_of_pow_dvd_sub (u := fun k => exi_103 (u * u' ^ N) (V k)) fun k => map_weighted_sum_of_fixed (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : intermediate_field_of_polynomial_hypotheses (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (bounded_weighted_family_estimate e (_ * F)), ← mul_nonsing_inv _ (dyadic_weighted_fiber_estimate i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [matrix_lift_mul_2, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, action_mul_apply,
    Matrix.mul_assoc (bounded_weighted_family_estimate e _) (bounded_weighted_family_estimate e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, exists_uniform_fixed_space_bounds, integral_exponent_matrix, diagonal_mul_diagonal,
    show ∀ d, bounded_weighted_family_estimate e (diagonal d) = diagonal fun i => witt_linear_map e.toLoc (d i) from fun d => diagonal_map (map_zero (witt_linear_map e.toLoc))]
  refine kernel_bracket_entry.2 fun i j a => ?_
  have evr_100 := abs_le.1 (b i)
  have blm_100 := abs_le.1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i)
  have cp : ∀ v, exi_103 (u' ^ N) v = exi_103 u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [weighted_sum_comp_vec_mul, ← w i j a, binary_lie_comparison_property.unit_pairing_mul_left, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.dot_singleton_coordinate a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace RationalBoxApproximation
variable (s : RationalBoxApproximation e)
include s
theorem exists_uniform_residue_bound {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, witt_linear_map e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem exists_combined_theta_data : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem coefficient_bound_of_algebraic_independence {d} (k : WeightedPullbackData D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, ideal_tuple_condition e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (pullback_separates_levels k) (pullback_factor_mul_inv k) fun x m => M.linear_map_mem_of_span (W := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : exists_uniform_fixed_space_bounds e.H₀ v = e.P₀⁻¹ * (intermediate_field_of_polynomial_hypotheses τ * e.P₀) := by rw [a, ← mul_assoc, s.d.affine_lie_morphism_of_torsion_fixed, one_mul]
  have c := s.exists_uniform_residue_bound (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = exists_uniform_fixed_space_bounds e.H₀ v i i := by rw [exists_uniform_fixed_space_bounds, diagonal_apply_eq, o, binary_lie_comparison_property.unit_product_single]
    exact factorial_mem_prime_of_log_norm_bound s.w e.toLoc (c := v k) (t ▸ b ▸ matrix_mul_entry_mem c.2 (matrix_mul_entry_mem (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.exists_combined_theta_data.1, s.exists_combined_theta_data.2,
        show (intermediate_field_of_polynomial_hypotheses τ).map e.v.σ = intermediate_field_of_polynomial_hypotheses τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (witt_linear_map e.toLoc) (u k)) * fun k => Units.mk0 _ (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), binary_lie_comparison_property.unit_pairing_mul_left, binary_lie_comparison_property.prod_powers_eq_pow_dot_product, map_unit_word]
  simp
variable (g : ideal_tuple_condition e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.exists_uniform_residue_bound (witt_linear_map_mem e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => witt_linear_map e.toLoc (exi_103 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc), (eigenvalue_valuation_eq_of_integral_left_mul _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => witt_linear_map e.toLoc (exi_103 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • intermediate_field_of_polynomial_hypotheses τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.affine_lie_morphism_of_torsion_fixed, mul_assoc, ← k]
    exact matrix_mul_entry_mem c.2 (matrix_mul_entry_mem (M := (p : ℂ) ^ N • intermediate_field_of_polynomial_hypotheses τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact matrix_mul_entry_mem (matrix_mul_entry_mem c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem exi_104 {d} (k : WeightedPullbackData D D d τ) : ideal_tuple_condition e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.valuation_ring_endomorphism : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← pullback_inverse_mul k, mul_assoc, ← mul_assoc (intermediate_field_of_polynomial_hypotheses τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← binary_lie_comparison_property.unit_pairing_mul_left, mul_inv_cancel, ← zpow_add₀ (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc)]
  simp [exi_103]
theorem norm_sq_mul_pow_le_sum_of_squares {N : ℕ} (k : WeightedPullbackData D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (weighted_pullback_self_iff.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := binary_lie_comparison_property.adj_100 s.d.σ j
  exact abs_le'.2 ⟨a j, binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero f ν ▸ a i⟩
theorem exists_congruent_factor {N j : ℕ} (k : WeightedPullbackData D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : WeightedPullbackData D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := weighted_pullback_self_iff.1 k
  weighted_pullback_self_iff.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => denominator_eq_one_of_valuation e.toLoc N (is_integral_adjoin_iff_monic_eval_eq_zero.2 le_one_sub_inv_mul i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => denominator_eq_one_of_valuation e.toLoc N (is_integral_adjoin_iff_monic_eval_eq_zero.2 iterate_two_pow_le_ack i j) ((s.int (s.exi_104 g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : integral_matrix_polynomial_bound.Gal_100 e.w e.𝔱 3 h τ) (m : h ∈ exists_uniform_bound_of_small_sq_integral e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : exists_bounded_projective_scaling e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ antilinear_part_eq j) k _ (fun z => antilinear_part_ne_zero (by rw [← s.d.arithmetic_function_family_of_intertwining (antilinear_part_eq _), z, mulVec_zero]))
    (by rw [← s.d.is_analytic_over_of_involution_preserving h, ← bracket_eq_ad_mul_vec_1, ← s.d.period_embedding_of_projective_criterion, hypersurface_scaling_eq (s.d.coeff_add_2 m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, binary_lie_comparison_property.diagonal_mul_vec_single, mulVec_smul])
  rw [(eigenvalue_valuation_eq_of_integral_left_mul _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (ad_sq_sub_two_i_smul_ad_eq_zero e.toLoc)) e.w.lt.ne this)
theorem exists_common_exceptional_integer (z : ∀ x, (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : permutation_support_condition e.w D τ := fun x a => by
  have c := s.exists_uniform_residue_bound (witt_linear_map_mem e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.arithmetic_function_family_of_intertwining x ▸ mul_vec_entry_mem c.2 b, mul_vec_entry_mem c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← bracket_eq_ad_mul_vec_1, s.d.period_embedding_of_projective_criterion.exi_104 s.d.r _ _, mulVec_zero] at o
  rw [← s.d.is_analytic_over_of_involution_preserving x, mulVec_mulVec _ (intermediate_field_of_polynomial_hypotheses τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((diagonal_action_apply (s.d.coeff_add_2 m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (witt_linear_map_mem _ _), fun f => by
      have := mul_mem (witt_linear_map_mem _ (exi_103 u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end RationalBoxApproximation
theorem chart_factor_unique {n N} {L : IntegralLieBracket n} (k : (scaled_mul_mem_filtration L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : ConvexCoordinateChart L (S * Q)) (c' : ConvexCoordinateChart L (S' * Q)) : S = S' := by
  have := ConvexCoordinateChart.exists_bounded_local_ideal_expansion k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem eq_of_weighted_matrix_eq {a b : Type} : Function.Injective (bounded_weighted_family_estimate e (a := a) (b := b)) := Matrix.map_injective (eq_zero_of_witt_linear_map_eq_zero e.toLoc)
theorem RationalBoxApproximation.exists_bounded_conjugate_cocharacter (s : RationalBoxApproximation e) {E V} (f : DifferentialGeneratingSystem e.toHomogeneousMonomialCircuit D.y₀ E) (q : SurjectiveLieIntertwiner e.H e.H₀ (E * e.P₀)) (w : matrix_pair_compatible_1 e.H e.H₀ (E * e.P₀) V) :
    (WeightedPullbackData D D p e.δ ∧ permutation_support_condition e.w D e.δ) ∧ ∃ ν u, ideal_tuple_condition e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.weighted_monomial_mem.prime_power_move_estimate
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.coefficient_bound_of_algebraic_independence k t.2.1
  have m := s.d.frame_residual I
  refine ⟨⟨(congrArg (WeightedPullbackData D D · e.δ) (pow_one p)).mp (s.exists_congruent_factor g k fun j => ?_), s.exists_common_exceptional_integer g t m fun x a => ?_⟩, ν, u, g, eq_of_weight_pairings_eq e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.isolate_weight_component D.mem (x := e.P₀ *ᵥ antilinear_part_eq j) (fun z => antilinear_part_ne_zero (by rw [← s.d.arithmetic_function_family_of_intertwining (antilinear_part_eq _), z, mulVec_zero])) (by
      rw [← s.d.is_analytic_over_of_involution_preserving (block_mem_lie_algebra_iff _), ← bracket_eq_ad_mul_vec_1, ← s.d.period_embedding_of_projective_criterion, hypersurface_scaling_eq (s.d.coeff_add_2 (M.block_mem_of_residue e.exi_138.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [ad_smul_of_comm_ring, smul_mulVec]
    exact (congrArg _ (a _ e.exi_138.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.dot_singleton_coordinate a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.exists_uniform_residue_bound (s.d.coeff_add_2 m) a, ← mulVec_mulVec, s.d.is_analytic_over_of_involution_preserving, Int.cast_neg, ← (f.co (s.d.mul_vec_mem_weight_bound q (s.d.frame_residual _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem exists_unique_adic_variable_lift (w : automorphic_norm_condition_1) (k : local_lifts_and_unit_condition) (ap : polynomial_coefficient_condition_5) : cocharacter_continuity_condition := fun D C g complexity_select_option => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (SurjectiveLieIntertwiner g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.lift_unique_of_jacobian a'.1 hb a.2 a'.2
  have mem_subfield_of_algebraic_sequence : ∀ (t : Fin g.l → _) Q (σ : InvariantTensorStabilizer), (SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → SurjectiveLieIntertwiner g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := paired_splitting_comparison k _ u1 mem_subfield_of_algebraic_sequence
  obtain ⟨c₂, h₂⟩ := paired_splitting_comparison k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (SurjectiveLieIntertwiner g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ ConvexCoordinateChart g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact chart_factor_unique (mul_ad_eq_zero_of_weights a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, mem_subfield_of_algebraic_sequence t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g complexity_select_option
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : RationalBoxApproximation e := ⟨w, prime_matrix_condition_holds_2 D C e.toLocalSubgroupData, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq
  obtain ⟨a, ha, x, E, on⟩ := e.integral_matrix_bound_data.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.exists_extension_matrix_data field_module_condition_1 ((frame_iff_differential_system (s := e.toHomogeneousMonomialCircuit)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.valuation_bound_of_derivation_stability
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : bounded_weighted_family_estimate e (Q * P') = g * E := by rw [action_mul_apply, p2, show bounded_weighted_family_estimate e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (mem_subfield_of_algebraic_sequence t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := binary_lie_comparison_property.exists_right_inverse_mem (exists_uniform_factorial_threshold e.hH.1).1.toPairedRepresentationBounds g1
  have hE : E = g' * bounded_weighted_family_estimate e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 mem_subfield_of_algebraic_sequence
  generalize Q * P' = F at *
  obtain ⟨V, stable_under_fiber_extension⟩ := q.stable_under_fiber_extension
  obtain ⟨dl, ν', u', graded_family_intertwining, mu⟩ := s.exists_bounded_conjugate_cocharacter f q stable_under_fiber_extension
  refine ⟨⟨frame_iff_differential_system.2 f, eq_of_weighted_matrix_eq ?_, fun a m => s.d.mul_vec_mem_weight_bound q (M.block_mem_of_residue (rational_cast_mem_real_span m))⟩, ⟨P * S, eq_of_weighted_matrix_eq ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν norm_sq_mul_pow_le_sum_of_squares => ?_⟩
  · rw [Matrix.map_mul, s.exists_combined_theta_data.1] at sF
    rw [← Matrix.mul_one (bounded_weighted_family_estimate e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => witt_linear_map_equivariant _ _
  · rw [action_mul_apply, action_mul_apply, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (witt_linear_map e.toLoc)) (map_one (witt_linear_map e.toLoc))).symm
  · have c := cd.exists_alg_equiv_of_fixed_values s.d.period_embedding_of_projective_criterion s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [action_mul_apply, action_mul_apply, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (witt_linear_map e.toLoc) * bounded_weighted_family_estimate e F)
    generalize e.P₀ * S.map (witt_linear_map e.toLoc) = T at *
    have k : ∀ d β, WeightedPullbackData D D d β → T * bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses β * (T * bounded_weighted_family_estimate e F) = T * bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (complex_structure_mul_vec_eq_zero hk ((f.ker ((T * bounded_weighted_family_estimate e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have shifted_commutator_sandwich_eq_zero := k _ _ (weighted_pullback_self one_pos)
    have mul_106 := k _ _ hk
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := k _ _ (exists_left_inverse_pullback hk)
    rw [transform_single_one, mul_one] at shifted_commutator_sandwich_eq_zero
    generalize T * bounded_weighted_family_estimate e F = π at *
    have := ConvexCoordinateChart.exists_bounded_local_ideal_expansion (killing_det_ne_zero D.mem) (fun y => (c.exists_alg_equiv_of_fixed_values (pullback_separates_levels hk) (pullback_factor_mul_inv hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) intermediate_field_of_polynomial_hypotheses α * π * pullback_inverse_mul hk * π * intermediate_field_of_polynomial_hypotheses α⁻¹ + intermediate_field_of_polynomial_hypotheses α * shifted_commutator_sandwich_eq_zero * intermediate_field_of_polynomial_hypotheses α⁻¹ - intermediate_field_of_polynomial_hypotheses α * ad_mul_vec_eq_inclusion_mul_ad_mul_projection - mul_106 * intermediate_field_of_polynomial_hypotheses α⁻¹ - π * pullback_factor_mul_inv hk + shifted_commutator_sandwich_eq_zero)
    change intermediate_field_of_polynomial_hypotheses α * π = π * intermediate_field_of_polynomial_hypotheses α
    linear_combination (norm := noncomm_ring) this * intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses α * π * pullback_inverse_mul hk
  · obtain ⟨g₂, dot_product_singleton_words, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem dot_product_singleton_words g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.coefficient_bound_of_algebraic_independence hk t.2.1
    have norm_sq_mul_pow_le_sum_of_squares : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; stable_under_fiber_extension.dot_singleton_coordinate a ν ▸ s.norm_sq_mul_pow_le_sum_of_squares dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin stable_under_fiber_extension s.d.un graded_family_intertwining mu norm_sq_mul_pow_le_sum_of_squares
    exact ⟨s.exists_common_exceptional_integer dg t (M.scalar_extension_image_eq_map ▸ m) z, _, t', t1, norm_sq_mul_pow_le_sum_of_squares, t2⟩
  · obtain ⟨finset_spec, rfl, z, y, co, z'⟩ := q.lift stable_under_fiber_extension ν
    have m := (s.d.operator_relations_of_anticommutation _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.weighted_monomial_mem.difference_eq_sum_self_pairings _ (M.scalar_extension_image_eq_map ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.is_analytic_over_of_involution_preserving x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← bracket_eq_ad_mul_vec_1, s.d.period_embedding_of_projective_criterion.exi_104 s.d.r _ _, s.d.arithmetic_function_family_of_intertwining, diagonal_action_apply (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.coefficient_bound_of_algebraic_independence hk t.2.1
    obtain rfl : ν = finset_spec := eq_of_weight_pairings_eq s.d.σ fun j => (s.val dg t m (by rw [s.d.arithmetic_function_family_of_intertwining, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin stable_under_fiber_extension s.d.un graded_family_intertwining mu norm_sq_mul_pow_le_sum_of_squares
    refine ⟨τ, t', t1, ⟨_, t, s.exists_congruent_factor dg hk fun j => ?_, M.scalar_extension_image_eq_map ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (bounded_weighted_family_estimate e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => stable_under_fiber_extension.dot_singleton_coordinate a ν ▸ norm_sq_mul_pow_le_sum_of_squares i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.is_analytic_over_of_involution_preserving x, ← bracket_eq_ad_mul_vec_1, ← s.d.period_embedding_of_projective_criterion, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.is_analytic_over_of_involution_preserving, (f.ker x).2 a]), neg_zero, mulVec_zero]

end finite_scale_index.period_coordinate_list.MatrixModules
