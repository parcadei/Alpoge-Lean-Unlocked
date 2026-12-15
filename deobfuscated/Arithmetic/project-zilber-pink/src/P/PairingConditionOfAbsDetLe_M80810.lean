import P.SumMulPowEqPowMulSum_M75616
import P.AevalPderivPolynomialAeval_M59550
import P.LieExtensionCompatibility_M74168
import P.ExistsGeometricBoundOfGenerators_M57893
import P.ExistsIntegralAdjointSeparator_M70851
import P.SemilinearDegreeTransfer_M63646

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix finite_scale_index finite_scale_index.L
open SiegelGeometry (power_series_order_ideal)
open SiegelGeometry.holds_for_admissible_forms (is_matrix_lie_algebra matrix_subspace_map_condition)
open is_admissible_matrix.holds_for_admissible_forms (projective_line_zero_count)
open finite_scale_index.holds_after_finite_extension (conjugate_point_condition InvariantPrincipalOpenData period_relation_action)
open finite_scale_index.holds_after_finite_extension.rational_subspace_weight_condition (is_form_mul map_mod_principal map_adjoint map_mod_smul)

section
variable {p : Type} [Fintype p] [DecidableEq p]
theorem triple_matrix_mul_apply {R : Type} [CommRing R] (A b A' : Matrix p p R) (i k : p) : (A * b * A') i k = ∑ l, ∑ m, b l m * (A i l * A' m k) := by
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem mul_single_mul_apply_1 {R : Type} [CommRing R] (A A' : Matrix p p R) (i l m k : p) : (A * single l m (1 : R) * A') i k = A i l * A' m k := by
  simp [triple_matrix_mul_apply, single_apply, ite_and]
theorem weighted_matrix_product_expansion {ι : Type} [Fintype ι] (c : ι → ℂ) (A A' : ι → Matrix p p ℂ) (b : Matrix p p ℂ) (i k : p) :
    (∑ t, c t • (A t * b * A' t - b)) i k =
      ∑ l, ∑ m, b l m * ∑ t, c t * (A t i l * A' t m k - (1 : Matrix p p ℂ) i l * (1 : Matrix p p ℂ) m k) := by
  have e := triple_matrix_mul_apply 1 b 1 i k
  rw [mul_one, one_mul] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, triple_matrix_mul_apply, smul_eq_mul]
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
def pairing_condition_of_abs_det_le (A : Matrix p p ℤ) : Matrix p p ℚ := A.map Int.cast

theorem exists_quartic_duplication_matrix (E : IsHypersurfacePresentation) {ι : Type} [Group ι] (Γ : Subgroup ι) (ρ : ι →* Matrix p p ℤ) (r : complex_coordinate_condition E.n ℚ →ₗ[ℚ] Matrix p p ℚ)
    (K : complex_coordinate_condition E.n ℝ → Matrix p p ℝ) (tendsto_inv_pow_at_top_zero : Function.Injective r) (r1 : ∀ x y, r (ad E.L ℚ x *ᵥ y) = r x * r y - r y * r x)
    (r2 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y, f.mapMatrix (K y) = r (f ∘ y)) {B : Set (complex_coordinate_condition E.n ℝ)} (h1 : B ⊆ E.X)
    (h2 : ∀ γ ∈ Γ, ∀ y ∈ B, ∃ y' ∈ B, K y' = projective_line_zero_count (ρ γ) * K y * projective_line_zero_count (ρ γ⁻¹))
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, i ∈ Γ) ∧ ∀ b,
      (K y - K y') * b - b * (K y - K y') = ∑ i ∈ s, c i • (projective_line_zero_count (ρ i) * b * projective_line_zero_count (ρ i⁻¹) - b)) :
    ∃ U, (∀ y ∈ B, E.lie_subspace_compatible U y ∧ B ⊆ E.analytic_sequence_of_auxiliary_hypotheses U y) ∧ ∀ x ∈ U, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → ι), (∀ i, γ i ∈ Γ) ∧ ∀ i l m k,
      ∑ t, c t * (ρ (γ t) i l * ρ (γ t)⁻¹ m k - ρ 1 i l * ρ 1 m k) = r x i l * ρ 1 m k - ρ 1 i l * r x m k := by
  let exists_alg_equiv_of_fixed_values : ι → Module.End ℚ (Matrix p p ℚ) := fun γ => LinearMap.mulLeftRight ℚ (pairing_condition_of_abs_det_le (ρ γ), pairing_condition_of_abs_det_le (ρ γ⁻¹))
  let T : complex_coordinate_condition E.n ℚ →ₗ[ℚ] Module.End ℚ (Matrix p p ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ r
  have hT : ∀ x b, T x b = r x * b - b * r x := fun _ _ => rfl
  have hc : ∀ γ b, (exists_alg_equiv_of_fixed_values γ - 1) b = pairing_condition_of_abs_det_le (ρ γ) * b * pairing_condition_of_abs_det_le (ρ γ⁻¹) - b := fun _ _ => rfl
  have mu : ∀ A A' : Matrix p p ℤ, pairing_condition_of_abs_det_le (A * A') = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le A' := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have c1 : ∀ γ δ, exists_alg_equiv_of_fixed_values (γ * δ) = exists_alg_equiv_of_fixed_values γ * exists_alg_equiv_of_fixed_values δ := fun γ δ => LinearMap.ext fun b => by
    show pairing_condition_of_abs_det_le (ρ (γ * δ)) * b * pairing_condition_of_abs_det_le (ρ (γ * δ)⁻¹) = pairing_condition_of_abs_det_le (ρ γ) * (pairing_condition_of_abs_det_le (ρ δ) * b * pairing_condition_of_abs_det_le (ρ δ⁻¹)) * pairing_condition_of_abs_det_le (ρ γ⁻¹)
    simp only [_root_.mul_inv_rev, map_mul, mu, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => exists_alg_equiv_of_fixed_values γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, exists_alg_equiv_of_fixed_values γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ (mul_mem hγ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show exists_alg_equiv_of_fixed_values γ * exists_alg_equiv_of_fixed_values δ - 1 - (exists_alg_equiv_of_fixed_values γ - 1) - (exists_alg_equiv_of_fixed_values δ - 1) = (exists_alg_equiv_of_fixed_values γ - 1) * (exists_alg_equiv_of_fixed_values δ - 1) by noncomm_ring] at this
    exact this
  let q : Matrix p p ℚ →+* Matrix p p ℝ := (Rat.castHom ℝ).mapMatrix
  have q0 : ∀ A, projective_line_zero_count A = q (pairing_condition_of_abs_det_le A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  have bracket_quadratic_form_le : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (q A * M) = A * f.mapMatrix M := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => is_form_mul f (M j k) (A i j))
  have definable_formula_exists_arrays : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (M * q A) = f.mapMatrix M * A := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => (congrArg f (mul_comm _ _)).trans
      ((is_form_mul f (M i j) (A j k)).trans (mul_comm _ _)))
  have eva_104 : ∀ (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) A, f.mapMatrix (t • q A) = f t • A := fun f t A =>
    Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((is_form_mul f t _).trans (mul_comm _ _))
  have definable_exists_finite_coefficient_data : ∀ (f : ℝ →ₗ[ℚ] ℚ) y y', r (f ∘ (y - y')) = r (f ∘ y) - r (f ∘ y') := fun f y y' =>
    (congrArg r (funext fun i => map_sub f _ _)).trans (map_sub r _ _)
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ (y - y') ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, evr_100, blm_100⟩ := h3 y hy y' hy'
    have : T (f ∘ (y - y')) = ∑ i ∈ s, f (c i) • (exists_alg_equiv_of_fixed_values i - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (blm_100 (q b))
      simp only [q0, ← map_mul, ← map_sub q, map_sub f.mapMatrix, map_sum, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, r2] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, definable_exists_finite_coefficient_data, e]
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (evr_100 i hi))
  refine ⟨𝒜.comap T, fun y hy => ⟨⟨h1 hy, fun x hx x' hx' => ?_, fun x hx => mem_real_span_of_rational_duals.2 fun f => ?_⟩,
    fun y' h => ⟨h1 h, mem_real_span_of_rational_duals.2 (v1 _ h _ hy)⟩⟩, fun x hx => ?_⟩
  · rw [Submodule.mem_comap, show T (ad E.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, r1]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx))
  · rw [linear_map_ad_mul_vec, ad_mul_vec_eq_neg_swap]
    obtain ⟨w, evr_100, blm_100⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨y', c2, curve_point_vanishing_of_fiber_hypotheses⟩ := h2 γ hγ y hy
      refine ⟨_, v1 _ c2 y hy f, ?_⟩
      rw [definable_exists_finite_coefficient_data, ← r2 f y', curve_point_vanishing_of_fiber_hypotheses, q0, q0, definable_formula_exists_arrays, bracket_quadratic_form_le, r2]
      rfl)) : 𝒜 ≤ ((𝒜.comap T).map r).comap (LinearMap.applyₗ (r (f ∘ y)))) hx
    exact neg_mem (tendsto_inv_pow_at_top_zero (blm_100.trans ((hT x _).trans (r1 x _).symm)) ▸ evr_100)
  · obtain ⟨n, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le hx)
    choose γ g1 g2 using fun i => (t i).2
    refine ⟨n, fun i => c i, γ, g1, fun i l m k => ?_⟩
    have o : pairing_condition_of_abs_det_le (ρ 1) = 1 := (congrArg pairing_condition_of_abs_det_le (map_one ρ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one)
    have e : ∑ t, c t • (pairing_condition_of_abs_det_le (ρ (γ t)) * single l m 1 * pairing_condition_of_abs_det_le (ρ (γ t)⁻¹) - pairing_condition_of_abs_det_le (ρ 1) * single l m 1 * pairing_condition_of_abs_det_le (ρ 1)) =
        r x * single l m 1 * pairing_condition_of_abs_det_le (ρ 1) - pairing_condition_of_abs_det_le (ρ 1) * single l m 1 * r x := by
      rw [o, mul_one, mul_one, one_mul, ← hT, ← ht, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl
    have e' := congrArg (fun M => ((M i k : ℚ) : ℂ)) e
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, mul_single_mul_apply_1, smul_eq_mul, pairing_condition_of_abs_det_le, map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast] using e'
end

theorem value_direct_sum_ge_log_card {D : IsHypersurfacePresentation} {k : RootCorootAxioms D.n} (e : D.aev_100 k = k) (H : ℕ → Submodule ℂ (transform_compatible D.n ℂ))
    (h : ∀ a ∈ k, ∀ s, ∀ b ∈ H s, map_mod_principal ℂ (ad D.L ℚ a) * b - b * map_mod_principal ℂ (ad D.L ℚ a) ∈ H (s + 1)) (m : ℕ) :
    ∀ a ∈ k, ∀ s, ∀ b ∈ H s, map_mod_principal ℂ (ad D.L ℚ a) * b - b * map_mod_principal ℂ (ad D.L ℚ a) ∈ H (s + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a ha s b hb
    induction e.ge ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h1, a', h2, rfl⟩ := hx
      have := sub_mem (h a h1 _ _ (ih a' h2 s b hb)) (Nat.add_right_comm _ 1 m ▸ ih a' h2 _ _ (h a h1 s b hb))
      rw [ad_mul_vec_eq_commutator, map_sub, map_mul, map_mul]
      convert this using 1
      noncomm_ring
    | zero => rw [ad_zero_2, map_zero, zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y hx hy a a' => rw [ad_add_3, map_add, add_mul, mul_add, add_sub_add_comm]; exact add_mem (a (e.le hx)) (a' (e.le hy))
    | smul t x hx a => rw [ad_smul_of_comm_ring, map_mod_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (a (e.le hx))

variable {g r : ℕ}
def wt : power_series_order_ideal (g + r) → ℕ := Sum.elim (Fin.addCases (fun _ => 1) fun _ => 0) (Fin.addCases (fun _ => 1) fun _ => 2)
theorem weight_dichotomy (i : power_series_order_ideal (g + r)) : (∃ i', i = Sum.map (Fin.castAdd r) (Fin.castAdd r) i' ∧ wt i = 1) ∨
    (wt i = 0 ∧ ∀ γ : SiegelGeometry.GermExpressionBound (g + r), is_admissible_matrix.laurent_series_compatible γ → ∀ l, γ.1 l i = (1 : SiegelGeometry.upper_half_plane_relation _ ℤ) l i) ∨
      wt i = 2 ∧ ∀ γ : SiegelGeometry.GermExpressionBound (g + r), is_admissible_matrix.laurent_series_compatible γ → ∀ l, γ.1 i l = (1 : SiegelGeometry.upper_half_plane_relation _ ℤ) i l := by
  rcases i with i | i <;> induction i using Fin.addCases with
  | left i => first | exact .inl ⟨.inl i, rfl, by simp [wt]⟩ | exact .inl ⟨.inr i, rfl, by simp [wt]⟩
  | right i => first
    | exact .inr (.inl ⟨by simp [wt], fun γ h l => by simpa [is_admissible_matrix.low, one_apply, Pi.single_apply] using congrFun (h i) l⟩)
    | refine .inr (.inr ⟨by simp [wt], fun γ h l => ?_⟩)
      have := congrArg (is_admissible_matrix.low ℤ g i ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
      have e : is_admissible_matrix.low ℤ g i ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g i)) 1 := by
        ext (k | k) <;> simp [is_admissible_matrix.low, J, one_apply, Pi.single_apply, eq_comm]
      simp only [← vecMul_vecMul, vecMul_transpose, h i, e, neg_vecMul, neg_inj] at this
      simpa [one_apply, Pi.single_apply, eq_comm] using congrFun this l
theorem block_vanishing_and_germ_bound (n : Type) {i l : power_series_order_ideal (g + r)} (h : wt l ≤ wt i) : ∃ (e : ℤ) (P Q : (power_series_order_ideal g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧
    (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧ ∀ γ : SiegelGeometry.GermExpressionBound (g + r), is_admissible_matrix.laurent_series_compatible γ → ∀ δ,
      γ.1 i l = e * fromBlocks (fromBlocks (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1) 0 0 δ) 0 0 1 P Q := by
  have k : (∀ γ : SiegelGeometry.GermExpressionBound (g + r), is_admissible_matrix.laurent_series_compatible γ → γ.1 i l = (1 : SiegelGeometry.upper_half_plane_relation _ ℤ) i l) → _ := fun k => (⟨(1 : SiegelGeometry.upper_half_plane_relation _ ℤ) i l, .inr (), .inr (),
    fun h => one_apply_ne fun e => h.ne' (congrArg wt e), fun _ => rfl, fun γ a _ => (k γ a).trans (mul_one _).symm⟩ :
    ∃ (e : ℤ) (P Q : (power_series_order_ideal g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧ (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧
      ∀ γ : SiegelGeometry.GermExpressionBound (g + r), is_admissible_matrix.laurent_series_compatible γ → ∀ δ, γ.1 i l = e * fromBlocks (fromBlocks (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1) 0 0 δ) 0 0 1 P Q)
  rcases weight_dichotomy i with ⟨i, rfl, a⟩ | a | a
  · rcases weight_dichotomy l with ⟨l, rfl, b⟩ | b | b
    exacts [⟨1, .inl (.inl i), .inl (.inl l), by omega, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩, k (b.2 · · _), by omega]
  · rcases weight_dichotomy l with ⟨l, rfl, b⟩ | b | b
    exacts [by omega, k (b.2 · · _), by omega]
  · exact k (a.2 · · _)

def low {n : Type} (𝔥 : Submodule ℂ (Matrix (power_series_order_ideal (g + r) ⊕ n) (power_series_order_ideal (g + r) ⊕ n) ℂ)) (s : ℕ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {b | ∃ b₁, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) ∧ fromBlocks b₁ 0 0 b ∈ 𝔥}
  zero_mem' := ⟨0, fun _ _ _ => rfl, by rw [fromBlocks_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', m'⟩ => ⟨a + b, fun i k e => by rw [Matrix.add_apply, h i k e, h' i k e, add_zero],
    by simpa only [fromBlocks_add, add_zero] using add_mem m m'⟩
  smul_mem' := fun t _ ⟨a, h, m⟩ => ⟨t • a, fun i k e => by rw [Matrix.smul_apply, h i k e, smul_zero],
    by simpa only [fromBlocks_smul, smul_zero] using 𝔥.smul_mem t m⟩
theorem finsupp_weight_bound (i : power_series_order_ideal (g + r)) : wt i ≤ 2 := by rcases weight_dichotomy i with ⟨_, -, a⟩ | a | a <;> omega
variable {B : PeriodDomainRepresentation g}
def coordinate_matrix_linear_map_2 (b : Fin B.LieDirectSumDecomposition.n → SiegelGeometry.upper_half_plane_relation g ℤ) (F : Type) [CommRing F] :
    complex_coordinate_condition B.E.n F →ₗ[F] Matrix ((power_series_order_ideal g ⊕ Fin B.D.n) ⊕ Unit) ((power_series_order_ideal g ⊕ Fin B.D.n) ⊕ Unit) F := Fintype.linearCombination F fun i =>
  (fromBlocks (Sum.elim (fun i => fromBlocks (b i) 0 0 0) (fun i => fromBlocks 0 0 0 (B.D.L.c i)) (B.e.symm i)) 0 0 0).map Int.cast
theorem adjoint_block_formula (b : Fin B.LieDirectSumDecomposition.n → SiegelGeometry.upper_half_plane_relation g ℤ) (F : Type) [CommRing F] (x x') :
    coordinate_matrix_linear_map_2 b F (fib_100.thi_100 B.e x x') = fromBlocks (fromBlocks (fib_100.coordinate_neighborhood.commute_or_bounded_common_multiple F b x) 0 0 (ad B.D.L F x')) 0 0 0 := by
  rw [coordinate_matrix_linear_map_2, Fintype.linearCombination_apply, ← B.e.sum_comp, fib_100.coordinate_neighborhood.fixed_pair_count, ad]
  ext ((i | i) | i) ((k | k) | k) <;> simp [Matrix.sum_apply, fib_100.int_102.frame_matrix_inl, fib_100.int_102.frame_right_apply]

theorem signed_cone_action_compatibility (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) {L M : ℕ} (G : SignedConeAction B r L M) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (conjugate_point_condition G.exists_iterate_stable_prime_subset d e)} {Γ} {𝔥 : Submodule ℂ (holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset ℂ)} (local_orbit_comparison : InvariantPrincipalOpenData h S Γ) (cn : IsConnected S) (lie : is_matrix_lie_algebra 𝔥)
    (eventually_analytic_orbit_relation : ∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)) (eval_sum_elim_eq_algebra_map_mul : ∀ b ∈ 𝔥, ∃ b₁ b₂, b = fromBlocks b₁ 0 0 b₂) :
    ∃ U : RootCorootAxioms B.E.n, (∀ p ∈ S, B.E.lie_subspace_compatible U (B.image_kernel_factorizations (G.field_range_le_of_ratios_generate p.2.1)) ∧ ∀ q ∈ S, B.image_kernel_factorizations (G.field_range_le_of_ratios_generate q.2.1) ∈ B.E.analytic_sequence_of_auxiliary_hypotheses U (B.image_kernel_factorizations (G.field_range_le_of_ratios_generate p.2.1))) ∧
      ∀ k : RootCorootAxioms B.D.n, B.D.aev_100 k = k → (∀ a ∈ k, fib_100.thi_100 B.e 0 a ∈ U) → ∀ z ∈ derivation_residue_set k, fromBlocks 0 0 0 (ad B.D.L ℂ (block_mem_lie_algebra_iff z)) ∈ 𝔥 := by
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := representation_eq_blocks a x j G
  obtain ⟨b, -, dyadic_quadratic_valuation_bound⟩ := fib_100.coordinate_neighborhood.exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  have product_mem_shifted_level : ∀ p ∈ S, p.2.1 ∈ G.exists_iterate_stable_prime_subset.X := fun p hp => (local_orbit_comparison.mem p hp).2 1 (one_mem _)
  have eK : ∀ p ∈ S, coordinate_matrix_linear_map_2 b ℝ (B.image_kernel_factorizations (G.field_range_le_of_ratios_generate p.2.1)) = (2 : ℝ)⁻¹ • R.K p.2.1 := fun p hp => by
    rw [r2, PeriodDomainRepresentation.image_kernel_factorizations, adjoint_block_formula, dyadic_quadratic_valuation_bound.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting (G.field_range_le_of_ratios_generate p.2.1).1) (product_mem_shifted_level p hp).1.2]
    simp only [fromBlocks_smul, smul_zero, inv_smul_smul₀ (two_ne_zero' ℝ)]
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := exists_quartic_duplication_matrix B.E Γ R.ρ (coordinate_matrix_linear_map_2 b ℚ) (coordinate_matrix_linear_map_2 b ℝ) (B := (fun p => B.image_kernel_factorizations (G.field_range_le_of_ratios_generate p.2.1)) '' S) (fun y y' e => by
      obtain ⟨y₁, y₂, rfl⟩ := fib_100.int_102.exists_frame_coordinates B.e y
      obtain ⟨h_loc_5272, y₂', rfl⟩ := fib_100.int_102.exists_frame_coordinates B.e y'
      simp only [adjoint_block_formula, fromBlocks_inj] at e
      rw [dyadic_quadratic_valuation_bound.common_multiple_map_injective e.1.1, ad_injective_1 B.D.mem e.1.2.2.2]) (fun y y' => by
      obtain ⟨y₁, y₂, rfl⟩ := fib_100.int_102.exists_frame_coordinates B.e y
      obtain ⟨h_loc_5272, y₂', rfl⟩ := fib_100.int_102.exists_frame_coordinates B.e y'
      simp only [B.prod_map_permuted_ratio.1, fib_100.int_102.block_diagonal_mul_vec_1, adjoint_block_formula, block_diagonal_mul_2, dyadic_quadratic_valuation_bound.exists_integral_commutator_expansion, ad_mul_vec_eq_commutator, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
        add_zero, mul_zero])
    (fun f y => by
      have : ∀ (t : ℝ) (n : ℤ), f (t * n) = f t * n := fun t n => by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [coordinate_matrix_linear_map_2, coordinate_matrix_linear_map_2, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.ext fun l m => this _ _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨dyadic_quadratic_valuation_bound.bij.1 (product_mem_shifted_level p hp).1.2, (G.c.bij.1 _ (product_mem_shifted_level p hp).2).1⟩)
    (fun γ hγ => Set.forall_mem_image.2 fun p hp => ⟨_, ⟨_, local_orbit_comparison.der_100 γ hγ p hp, rfl⟩, by
      rw [eK _ (local_orbit_comparison.der_100 γ hγ p hp), eK p hp, mul_smul_comm, smul_mul_assoc, ← add_le_mul_add_div γ _ (product_mem_shifted_level p hp)]
      rfl⟩) (Set.forall_mem_image.2 fun p hp => Set.forall_mem_image.2 fun q hq => by
      obtain ⟨s, t, evr_100, blm_100⟩ := holds_after_finite_extension.comp_add_vector holds_after_finite_extension.dedekind_valuation_criterion holds_after_finite_extension.analytic_differential_1 (holds_after_finite_extension.addition_formula_derivatives holds_after_finite_extension.dedekind_valuation_criterion holds_after_finite_extension.coordinate_field_holds holds_after_finite_extension.continuous_norm_estimate_1 holds_after_finite_extension.analytic_derivative_hypothesis_holds holds_after_finite_extension.analytic_continuity_criterion_holds) _ d e h S Γ local_orbit_comparison cn _ R p hp q hq
      refine ⟨s, fun i => 2⁻¹ * t i, evr_100, fun b => ?_⟩
      simp only [eK p hp, eK q hq, ← smul_sub, smul_mul_assoc, mul_smul_comm, blm_100, Finset.smul_sum, smul_smul])
  refine ⟨U, fun p hp => ⟨(u1 _ ⟨p, hp, rfl⟩).1, fun q hq => (u1 _ ⟨p, hp, rfl⟩).2 ⟨q, hq, rfl⟩⟩, fun k pf hk => ?_⟩
  have step : ∀ y ∈ k, ∀ s b₁ b₂, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) →
      (∀ a ∈ 𝔥, a * fromBlocks b₁ 0 0 b₂ - fromBlocks b₁ 0 0 b₂ * a ∈ 𝔥) →
      map_mod_principal ℂ (ad B.D.L ℚ y) * b₂ - b₂ * map_mod_principal ℂ (ad B.D.L ℚ y) ∈ low 𝔥 (s + 1) := fun y hy s b₁ b₂ lo galois_valuation_estimate => by
    obtain ⟨n, c, γ, g1, g2⟩ := mem_subfield_of_algebraic_sequence _ (hk y hy)
    simp only [adjoint_block_formula, map_zero, r1] at g2
    refine ⟨∑ t, c t • (SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ (γ t).1.1 * b₁ * SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ (γ t)⁻¹.1.1 - b₁), fun i k e => ?_, ?_⟩
    · rw [weighted_matrix_product_expansion]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
      have n1 := mt (lo l m) n0
      have o : (1 : SiegelGeometry.upper_half_plane_relation (g + r) ℂ) = SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ (1 : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset).1.1 := (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
      have P : ∀ δ : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset, is_admissible_matrix.laurent_series_compatible δ.1.1 := fun δ => is_admissible_matrix.germ_computable_of_mem a.l δ.1.2
      simp only [o, SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring, map_apply]
      by_cases c1 : wt l < wt i
      · obtain ⟨e, _, _, d1, -, d2⟩ := block_vanishing_and_germ_bound Unit c1.le
        simp only [d2 _ (P _) 0, d1 c1, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      by_cases c2 : wt k < wt m
      · obtain ⟨e, _, _, d1, -, d2⟩ := block_vanishing_and_germ_bound Unit c2.le
        simp only [d2 _ (P _) 0, d1 c2, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      obtain ⟨e₁, P₁, Q₁, -, d1, d2⟩ := block_vanishing_and_germ_bound (Fin B.D.n) (show wt l ≤ wt i by omega)
      obtain ⟨e₂, P₂, Q₂, -, d3, analytic_complexity_bound⟩ := block_vanishing_and_germ_bound (Fin B.D.n) (show wt k ≤ wt m by omega)
      have := congrArg ((e₁ * e₂ : ℂ) * ·) (g2 P₁ Q₁ P₂ Q₂)
      simp only [d1, d3, Rat.cast_zero, zero_mul, mul_zero, sub_zero, Finset.mul_sum] at this
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [d2 _ (P _) (γ t).2.1.1, analytic_complexity_bound _ (P _) (γ t)⁻¹.2.1.1, d2 _ (P 1) (1 : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset).2.1.1, analytic_complexity_bound _ (P 1) (1 : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset).2.1.1]
      simp only [Int.cast_mul]
      ring
    · have : map_mod_principal ℂ (ad B.D.L ℚ y) * b₂ - b₂ * map_mod_principal ℂ (ad B.D.L ℚ y) = ∑ t, c t • (exists_congruent_lift_of_small_coordinates ℂ (γ t).2.1 * b₂ * exists_congruent_lift_of_small_coordinates ℂ (γ t)⁻¹.2.1 - b₂) := by
        ext i k
        rw [weighted_matrix_product_expansion, ← mul_one (_ * b₂), ← one_mul (b₂ * _), ← mul_assoc 1, Matrix.sub_apply, triple_matrix_mul_apply, triple_matrix_mul_apply, ← matrix_lift_one]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => congrArg _
          (g2 (.inl (.inr i)) (.inl (.inr l)) (.inl (.inr m)) (.inl (.inr k))).symm
      convert sum_mem fun t (_ : t ∈ Finset.univ) => 𝔥.smul_mem (c t) (eventually_analytic_orbit_relation _ (g1 t) 𝔥 _ lie galois_valuation_estimate)
      have s : ∀ δ : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset, period_relation_action ℂ δ (fromBlocks b₁ 0 0 b₂) = fromBlocks (SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ δ.1.1 * b₁ * SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring ℂ δ⁻¹.1.1) 0 0
          (exists_congruent_lift_of_small_coordinates ℂ δ.2.1 * b₂ * exists_congruent_lift_of_small_coordinates ℂ δ⁻¹.2.1) := fun δ => by
        rw [period_relation_action, integral_block_matrix_formula, integral_block_matrix_formula, block_diagonal_mul_2, block_diagonal_mul_2, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Int.cast_mul, ← Units.val_mul,
          ← map_mul, ← Prod.fst_mul, inv_mul_cancel, Prod.fst_one, map_one, Units.val_one, Int.cast_one, one_smul]
      simp only [this, s]
      ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
  have out : ∀ b ∈ low 𝔥 5, fromBlocks 0 0 0 b ∈ 𝔥 := fun b ⟨b₁, h1, h2⟩ =>
    (Matrix.ext fun i k => h1 i k (by have := finsupp_weight_bound k; omega) : b₁ = 0) ▸ h2
  have a2 : ∀ y ∈ B.D.aev_100 k, map_mod_principal ℂ (ad B.D.L ℚ y) ∈ low 𝔥 5 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hy
      rw [ad_mul_vec_eq_commutator, map_sub, map_mul, map_mul]
      refine step y hy 4 0 _ (fun _ _ _ => rfl) fun t ht => ?_
      obtain ⟨t₁, t₂, rfl⟩ := eval_sum_elim_eq_algebra_map_mul t ht
      have := out _ (neg_mem (value_direct_sum_ge_log_card pf (low 𝔥) (fun y hy s b ⟨b₁, h1, h2⟩ => step y hy s b₁ b h1 fun t ht => lie t ht _ h2) 4 y' hy' 0 t₂
        ⟨t₁, fun i k e => by have := finsupp_weight_bound i; omega, ht⟩))
      rwa [block_diagonal_mul_2, block_diagonal_mul_2, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_zero, zero_mul, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, ← sub_eq_add_neg, ← neg_sub]
    | zero => rw [ad_zero_2, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [ad_add_3, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [ad_smul_of_comm_ring, map_mod_smul]; exact Submodule.smul_mem _ _ ha
  refine fun z hz => out _ ?_
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y) = fun i => (y i : ℂ) from funext fun _ => Complex.ofReal_ratCast _, ← map_adjoint]
    exact a2 y (pf.ge hy)
  | zero => rw [show block_mem_lie_algebra_iff (0 : complex_coordinate_condition B.D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, ad_zero_2]; exact zero_mem _
  | add a b _ _ ha hb => rw [show block_mem_lie_algebra_iff (a + b) = block_mem_lie_algebra_iff a + block_mem_lie_algebra_iff b from funext fun _ => Complex.ofReal_add _ _, ad_add_3]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show block_mem_lie_algebra_iff (t • a) = (t : ℂ) • block_mem_lie_algebra_iff a from funext fun _ => Complex.ofReal_mul _ _, ad_smul_of_comm_ring]; exact Submodule.smul_mem _ _ ha
end ArithmeticMatrix.A
