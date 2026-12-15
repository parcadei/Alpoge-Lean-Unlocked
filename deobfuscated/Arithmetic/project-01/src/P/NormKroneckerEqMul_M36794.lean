import P.FieldRangeLeOfRatiosGenerate_M86899
import P.AlgebraicIndependentOfAdjoinEqTop_M22744
import P.LieWordBoundOfInjectiveSumElim_M95177

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.PrimeIdealExtensions
open MvPolynomial IntermediateField DynamicalSetting_1 Set
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)
open UniformBounds_1.IntermediateAlgebras (vanishing_ideal_1 mem_vanishing_ideal_iff vanishing_ideal_prime_of_irreducible height_irreducible_le irreducible_subset local_mean_square_mono encard_bi_union_le_mul)
variable {k : Type} [Field k] {N : ℕ}

theorem norm_kronecker_eq_mul {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : IterateUpperBound δ k K) : IterateUpperBound δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem generic_point_degree_comparison {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (abv_100 : IterateUpperBound δ' k W) : Dominates_1 δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, abv_100⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem prime_quotient_substitution_relations {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : Dominates_1 δ X) : Dominates_1 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, abv_100⟩ := c
  exact generic_point_degree_comparison h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (norm_kronecker_eq_mul h abv_100)

theorem algebraic_independent_of_adjoin_eq_top {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight_1 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, Irred_1 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ CutOutInWeight_1 e Z ∧ (D e Z → complex_realization_condition (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight_1 δ X → (∀ Z, Irred_1 X Z → (N : ℕ∞) < (vanishing_ideal_1 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, Irred_1 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ CutOutInWeight_1 e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z int_109 => int_109.elim⟩
    obtain ⟨Z, int_109, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z int_109).1).not_ge ?_).elim
    simpa using height_irreducible_le (h3 Z int_109).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ poi_100 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred_1 X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ CutOutInWeight_1 e Y ∧ ¬ D e Y := fun Z int_109 => by
      obtain ⟨iZ, e, e1, e2, nat_matrix_cast, t⟩ := unit_equation_ratio_height_le Z int_109
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, projection_eq_of_bracket_eq_zero⟩ := t q
        obtain ⟨𝒴, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := nat_matrix_cast
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishing_ideal_prime_of_irreducible iZ
            have := vanishing_ideal_prime_of_irreducible iY
            have lt : vanishing_ideal_1 Z < vanishing_ideal_1 Y := ⟨fun A hA => mem_vanishing_ideal_iff.2 fun y hy => mem_vanishing_ideal_iff.1 hA y (irreducible_subset iY hy).1,
              fun le => p2 (mem_vanishing_ideal_iff.1 (le (mem_vanishing_ideal_iff.2 fun y hy => (irreducible_subset iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, mixed_anticommutator_eq_scaled_delta, fun y hy => y2 ⟨⟨hy.1, projection_eq_of_bracket_eq_zero y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, lie_bracket_eq_zero_of_ne, weierstrass_coordinate_data, log_growth_bound_1⟩ := h_le_4472 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, lie_bracket_eq_zero_of_ne, weierstrass_coordinate_data, log_growth_bound_1⟩
        obtain ⟨T, -, hT⟩ := weierstrass_coordinate_data
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨irreducible_subset iZ (irreducible_subset iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, nat_matrix_cast, q⟩
    choose! f f1 f2 map_ring_bifiltration_exp_mul_exp using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_bi_union_le_mul (finite_of_encard_le_coe map_zeta_ratio_inv_action) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' map_zeta_ratio_inv_action le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, int_109, hermitian_lie_family⟩ := determinant_product_equations_of_fintype.ge hx.1
      obtain ⟨Y, hY, index_weight_2⟩ := f2 Z int_109 ⟨hermitian_lie_family, hx.2⟩
      exact ⟨Y, mem_biUnion int_109 hY, index_weight_2⟩
    · obtain ⟨Z, int_109, hY⟩ := mem_iUnion₂.1 hY
      exact map_ring_bifiltration_exp_mul_exp Z int_109 Y hY

theorem exists_bounded_nonvanishing_multiplier {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem exists_bounded_irreducible_cover_1 (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) (cmp : UniformPoints_1.general_type_finite_sup_condition) (exists_universal_support_polynomial : Uniform_1) {μ : ℕ → ℕ} (period_growth : Computable μ) : Uniformly_1 fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ CutOutInWeight_1 e Z ∧ ¬ Dominates_1 (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := exists_universal_support_polynomial
  have c1 : Computable fun δ => δ + c δ := ((arithmetic_analytic_parametrization_base_change id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((arithmetic_analytic_parametrization_base_change _ fun δ => μ (δ + c δ)).2 c1 (period_growth.comp c1)).1
  have curve_point_vanishing_of_fiber_hypotheses : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((arithmetic_analytic_parametrization_base_change _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, curve_point_vanishing_of_fiber_hypotheses, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((arithmetic_analytic_parametrization_base_change (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (exists_bounded_nonvanishing_multiplier cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X total_degree_X_and_coeff_le_one => ?_⟩
  obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := algebraic_independent_of_adjoin_eq_top (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => Dominates_1 (μ e) Z) (K := (K : Set k)) (fun δ d Y weierstrass_coordinate_data => by
    obtain ⟨𝒴, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hc δ k N (l.trans d) Y weierstrass_coordinate_data
    refine ⟨𝒴, mixed_anticommutator_eq_scaled_delta.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(h_le_4472 Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      local_mean_square_mono (by omega) (h_le_4472 Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (local_mean_square_mono (by omega) (h_le_4472 Z m).2) (prime_quotient_substitution_relations (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X total_degree_X_and_coeff_le_one fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun Z m => ⟨(unit_equation_ratio_height_le Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, spe_100⟩ := (unit_equation_ratio_height_le Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), spe_100⟩

theorem local_orbit_comparison (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : UniformPoints_1.matrix_growth_condition_1 := by
  intro cmp exists_universal_support_polynomial
  refine ⟨fun μ period_growth => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := exists_bounded_irreducible_cover_1 arithmetic_analytic_parametrization_base_change cmp exists_universal_support_polynomial period_growth
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X total_degree_X_and_coeff_le_one => ?_⟩
    obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := h k σ N l t ht K hK X total_degree_X_and_coeff_le_one
    exact ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun Z m => ⟨(unit_equation_ratio_height_le Z m).1, (unit_equation_ratio_height_le Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := exists_bounded_irreducible_cover_1 arithmetic_analytic_parametrization_base_change cmp exists_universal_support_polynomial Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X total_degree_X_and_coeff_le_one hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X total_degree_X_and_coeff_le_one
  refine (UniformBounds_1.FormalSeriesSpan.lie_102 𝒵 _ hu fun Z int_109 => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z int_109
  obtain ⟨L, _, _, ξ, hξ⟩ := UniformBounds_1.FormalSeriesSpan.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (generic_point_degree_comparison (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (norm_kronecker_eq_mul e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (irreducible_subset iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end UniformPoints_1.PrimeIdealExtensions
