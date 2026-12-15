import P.NormKroneckerEqMul_M86950
import P.IntermediateFieldLinearBound_M07179
import P.NormKroneckerEqMul_M94257
import P.PadicComplexValuation_M93450
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.G
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 ArithmeticPolynomials_5.C Function
open ValuedFieldExtensions_6.lie_subspace_compatible (exists_generic_evaluation mem_vanishing_ideal_iff_aeval_eq_zero)
open AlgebraicCoordinates_1.K (exi_111 Top power_series_evaluation_condition compatible_level_coordinates)
open ValuedFieldExtensions_3.DeterminantSemiInvariant (difference_eq_sum_self_pairings eval_radial_eq_aeval_smul coeff_eq_aeval_homogeneous_component)
open ValuedFieldExtensions_3.CompatibleValuationFamily (exists_ball_eventually_regular eval_bind_sum_elim)
attribute [local irreducible] exists_ring_maps_with_nilpotent_images
variable {M δ e n x r : ℕ} {p : Ideal (OrthogonalTripotentDecomposition M base_field)} {S : HomogeneousFieldForms.CompatibleValuationFamily.HomogeneousCoordinateMap (M := M) affineHeight_1 δ e n} {Ω : Type} [Field Ω] [Algebra base_field Ω] {z : Fin (M + 1) → Ω}

def V (S : HomogeneousFieldForms.CompatibleValuationFamily.HomogeneousCoordinateMap (M := M) affineHeight_1 δ e n) (x : ℕ) : Set (OrthogonalTripotentDecomposition M base_field) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, EvenHeightInequalities (exists_ball_eventually_regular S.g) δ x a → eval a P = 0}
def val_166 (S : HomogeneousFieldForms.CompatibleValuationFamily.HomogeneousCoordinateMap (M := M) affineHeight_1 δ e n) (x r : ℕ) : Set (Ideal (OrthogonalTripotentDecomposition M base_field)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem val_166.dist_le_of_approximates_linear {x' : ℕ} (h : x ≤ x') : val_166 S x' r ⊆ val_166 S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem polynomial_growth_filtration : AlgebraicCoordinates_1.K.PolynomialGrowthFiltration (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem algebraic_independent_iff_eval_matrix {u : Fin r → Fin (M + 1)} : compatible_level_coordinates (z ∘ u) ↔ ∀ P, rename u P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem exists_series_point_rank_ge : eval_eq_zero_of_mapped_theta_vanishing base_field z ∈ val_166 S x r ↔ power_series_evaluation_condition (V S x) z ∧ (r : ℕ∞) ≤ exi_111 base_field z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (AlgebraicCoordinates_1.K.compatible_coordinates_iff_minor_rank_ge.1 (algebraic_independent_iff_eval_matrix.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, algebraic_independent_iff_eval_matrix.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : val_166 S x (r + 1) = ∅) (m : eval_eq_zero_of_mapped_theta_vanishing base_field z ∈ val_166 S x r) : Top (V S x) z := ⟨(exists_series_point_rank_ge.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (exists_series_point_rank_ge.2 ⟨o, by exact_mod_cast k⟩))) (exists_series_point_rank_ge.1 m).2⟩
theorem exists_uniform_valuation_bound_of_is_algebraic {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := flat_local_transfer_1 6 0 ((Le.measure_singleton_eq_zero (le_iterate _ _)).pow (.hei_100 h
  ((((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (le_iterate _ _))).hei_100 h').add Le.exists_exponential_counting_parameters).pow ((Le.mul (a := 1024) (b := 1024) Le.exists_exponential_counting_parameters Le.exists_exponential_counting_parameters).hei_100 (by norm_num)))))
theorem lie_102 (l : M + 2 ≤ x) (h : val_166 S x (r + 1) = ∅) : (val_166 S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := AlgebraicCoordinates_1.K.uniform_lie_comparison.complex_blocks_neg (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (polynomial_growth_filtration (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (exists_uniform_valuation_bound_of_is_algebraic b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := exists_generic_evaluation p m.1
  exact g L z (top h m)
theorem coefficient_property_of_finite_expansion (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : OrthogonalTripotentDecomposition M base_field, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra base_field L] (w : Fin (M + 1) → L), power_series_evaluation_condition (V S x) w → difference_eq_sum_self_pairings w ρ ≠ 0 → ∀ P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field z, difference_eq_sum_self_pairings w P = 0 := by
  obtain ⟨c, b, g⟩ := AlgebraicCoordinates_1.K.uniform_lie_comparison.exists_compatible_congruent_family (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) polynomial_growth_filtration t
  refine ⟨ρ, a.trans (exists_uniform_valuation_bound_of_is_algebraic b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := base_field)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := base_field) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (aeval_homogeneous_scaled w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem aeval_zero_of_pairing_zero {P : OrthogonalTripotentDecomposition M base_field} (h : difference_eq_sum_self_pairings z P = 0) : aeval z P = 0 := by
  simpa [h] using (eval_radial_eq_aeval_smul (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (eval_eq_zero_of_mapped_theta_vanishing base_field z) := fun P m j =>
  let ⟨_, _, a, b⟩ := coefficient_property_of_finite_expansion l t
  (coeff_eq_aeval_homogeneous_component P j).symm.trans (by rw [b Ω z t.1 (mt aeval_zero_of_pairing_zero a) P m, Polynomial.coeff_zero])

variable (A : HomogeneousFieldForms.CompatibleValuationFamily.HomogeneousCoordinateMap (M := M) affineHeight_1 δ e n)
theorem faithful_killing_representation (l : e ≤ x) {a : ValuedPolynomialAlgebra.number_field_coordinates M} (o : power_series_evaluation_condition (V A x) a) (h : exists_ball_eventually_regular A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : val_166 A x (r + 1) = ∅) (m : p ∈ val_166 A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ val_166 A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := exists_generic_evaluation p m.1
  have t := top h (val_166.dist_le_of_approximates_linear (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (eval_eq_zero_of_mapped_theta_vanishing base_field z).comap (bind₁ A.g) = eval_eq_zero_of_mapped_theta_vanishing base_field (cont_diff_at_complex_linear_apply A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine exists_series_point_rank_ge.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (eval_bind_sum_elim _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (exists_series_point_rank_ge.1 m).2.trans (AlgebraicCoordinates_1.K.minor_rank_le_of_span ?_)⟩
  obtain ⟨N, g, c⟩ := Moc_101.homogeneous_system_nonvanishing (I := eval_eq_zero_of_mapped_theta_vanishing base_field z) (F := A.g) fun a o => faithful_killing_representation A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine AlgebraicCoordinates_1.K.mem_closure_iff_is_algebraic.2 (ValuedFieldExtensions_6.lie_subspace_compatible.integral_of_all_valuation_overrings _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (Moc_101.valuation_le_coordinate_bound_1 O z i).trans ((pow_le_one_iff (by omega)).1 ((Moc_101.coordinate_pow_mem_of_homogeneous_system (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem integral_coordinate_specialization (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : val_166 A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc base_field := fun a => (RatFunc.X : RatFunc base_field) • (algebraMap base_field _ ∘ (A.u a).1)
  have ev : ∀ a {P : OrthogonalTripotentDecomposition M base_field} {d}, P.IsHomogeneous d → (P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [mem_vanishing_ideal_iff_aeval_eq_zero, E291425.aeval_smul_of_homogeneous_3 u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := val_166 A x 1) (f := fun a => eval_eq_zero_of_mapped_theta_vanishing base_field (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (EvenHeightInequalities.mono l' ((A.cont_diff_at_smul_fderiv_apply a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, algebraic_independent_iff_eval_matrix.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap base_field _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (lie_102 l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem iterated_finite_family_bound (l : ℕ) : ∃ g : Fin (M + 1) → OrthogonalTripotentDecomposition M base_field, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ exists_ball_eventually_regular g = (exists_ball_eventually_regular A.g)^[l] ∧
    ∀ p : Ideal (OrthogonalTripotentDecomposition M base_field), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X base_field j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => eval_bind_sum_elim g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem exists_bounded_rational_witness (cut : polynomial_degree_condition_11) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : val_166 A x (r + 2 + 1) = ∅)
    (ne : (val_166 A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : OrthogonalMatrixSplitting M κ δ'), D.AffineRelationSystem (T 40 x) G := by
  have x1 := le_iterate 40 x
  have extend_with_witnesses := hG.trans (le_iterate 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ val_166 A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ val_166 A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : ValuedPolynomialAlgebra.number_field_coordinates M, p ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a → (exists_ball_eventually_regular A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (val_166.dist_le_of_approximates_linear (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => faithful_killing_representation A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (eval_bind_sum_elim A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, com_109, shifted_commutator_sandwich_eq_zero, valuation_bound_polynomial_eval⟩ : ∃ p k, p ∈ val_166 A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (val_166.dist_le_of_approximates_linear (flat_local_transfer_1 3 9 (((Le.measure_singleton_eq_zero (by omega)).pow
      (Le.measure_singleton_eq_zero ((box_integer_coordinates a).trans extend_with_witnesses))).mul (Le.measure_singleton_eq_zero le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => val_166.dist_le_of_approximates_linear ((x1.trans extend_with_witnesses).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (lie_102 (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := val_166.dist_le_of_approximates_linear (up _) st
  have m := val_166.dist_le_of_approximates_linear (x1.trans extend_with_witnesses) st
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := iterated_finite_family_bound A k
  obtain ⟨L, _, _, z, rfl, -⟩ := exists_generic_evaluation p m.1
  have t := top h m
  have scaled_product_le : M + δ ^ k ≤ T 40 x := flat_local_transfer_1 3 6 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 6)).add ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 6)).pow (Le.measure_singleton_eq_zero shifted_commutator_sandwich_eq_zero)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg base_field (OrthogonalTripotentDecomposition M base_field ⧸ eval_eq_zero_of_mapped_theta_vanishing base_field z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ base_field (eval_eq_zero_of_mapped_theta_vanishing base_field z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field z, bind₁ g P ∈ eval_eq_zero_of_mapped_theta_vanishing base_field z := fun P a => ((lift_compatibility_of_intertwining _).symm.trans valuation_bound_polynomial_eval).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow com_109.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, scaled_product_le, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, derivation_coordinate_eq_sum, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := AlgebraicCoordinates_1.K.uniform_lie_comparison.exists_degree_bounded_coordinate_relations (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((exists_series_point_rank_ge.1 m).2.trans (AlgebraicCoordinates_1.K.complex_growth_of_finite_family z))
    refine cut base_field L _ _ (T 6 x) (z ∘ u) z ⟨algebraic_independent_iff_eval_matrix.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))), fun i => ?_⟩ base_field a
      fun P w y => v P w (y.trans (iterated_bound_of_le 40 le_rfl))
    obtain ⟨χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) polynomial_growth_filtration t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), algebraic_independent_iff_eval_matrix.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (exists_uniform_valuation_bound_of_is_algebraic b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← curve_point_vanishing_of_fiber_hypotheses]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, EvenHeightInequalities.exists_bounded_local_ideal_expansion⟩
    obtain ⟨p', p1, p2⟩ := CompatibleValuationFamily.exists_rational_eval_polynomial (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : exists_ball_eventually_regular g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := coefficient_property_of_finite_expansion (by omega) t
  obtain ⟨i, ist_101, ite_101⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 derivation_coordinate_eq_sum)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 ((Finset.mem_range_succ_iff.1 ist_101).trans
    ((box_integer_coordinates r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => aeval_zero_of_pairing_zero (add_le_mul_add_div base_field a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans extend_with_witnesses))) (fun s => w ((coeff_eq_aeval_homogeneous_component ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 ite_101
  show EvenHeightInequalities (exists_ball_eventually_regular g) _ G a
  rw [g2]
  exact (v'.mono (le_iterate 9 G)).iterated_finite_family_bound k

theorem dist_le_of_rare_residue_error (cut : polynomial_degree_condition_11) : valuation_reduction_principle := fun G _ le M δ e n k₀ two l exi_138 A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (map_padic_matrix_to_complex G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := map_padic_matrix_to_complex G) (fun x => (le_iterate 40 x).trans ((le _).trans (le_iterate 12 _))) i
  have step : ∀ x r, k₀ ≤ x → val_166 A x (r + 2 + 1) = ∅ → val_166 A (map_padic_matrix_to_complex G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := exists_bounded_rational_witness A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → val_166 A ((map_padic_matrix_to_complex G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := exists_generic_evaluation p m.1
      have := Nat.cast_le.1 ((exists_series_point_rank_ge.1 m).2.trans (AlgebraicCoordinates_1.K.complex_growth_of_finite_family z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (map_padic_matrix_to_complex G)^[M] k₀ ≤ (map_padic_matrix_to_complex G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (integral_coordinate_specialization A (by omega) ((c.trans ((le_iterate 9 _).trans exi_138)).trans n.le_succ) (this M 0 rfl)).not_ge ((transform_mono (by omega) c).trans exi_138)

end ValuedPolynomialAlgebra.G
