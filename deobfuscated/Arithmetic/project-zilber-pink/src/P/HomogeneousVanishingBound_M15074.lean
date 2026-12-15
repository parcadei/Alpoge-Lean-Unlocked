import P.ExistsAdjoinGeneratorSmulSq_M79621
import P.ExistsFactorialUnitThreshold_M26471
import P.IsDependentOverSetMono_M79974
import P.ArithmeticValuationConditionHolds_M06449

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A finite_scale_index.period_coordinate_list.MatrixModules finite_scale_index.RankedValueSpace AckermannBounds_1
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n N l l₀ R b p : ℕ} {H : WeightedLieBasis N l} {H₀ : WeightedLieBasis n l₀}

def local_subgroup_bound (R : ℕ) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (g : LocalSubgroupData D C) : Prop := ContainsSpecialLinear_1 R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, is_dependent_over_set R (g.P₀ i j)
def prime_bound_condition_1 (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (_ : X = uniform_matrix_algebra_condition P) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C), Top.is_admissible_form D → ∀ R, local_subgroup_bound R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), e.toLocalSubgroupData = g → c < p → P e c
theorem local_subgroup_bound.hom_100 {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {g : LocalSubgroupData D C} (h : local_subgroup_bound R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def TupleClosureAxioms (R k : ℕ) : ℕ := exists_uniform_valuation_bound_of_is_algebraic^[k] R
theorem map_coeff_fixed (k) : exists_uniform_valuation_bound_of_is_algebraic (TupleClosureAxioms R k) = TupleClosureAxioms R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem iterate_tuple_closure (j k) : exists_uniform_valuation_bound_of_is_algebraic^[j] (TupleClosureAxioms R k) = TupleClosureAxioms R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem ackermann_iterate_bound (k) : exists_uniform_valuation_bound_of_is_algebraic R ≤ TupleClosureAxioms R (k + 1) := iterate_le_iterate_of_le (k := 1) le_add_self R
theorem bound_of_large_radius (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : CompatibleLevelOperators R k ≤ TupleClosureAxioms R 2 :=
  pow_le_span_bounded_monomials (x := exists_uniform_valuation_bound_of_is_algebraic R) ((translated_subobject_le R).trans le_self_add) ((pow_le_span_bounded_monomials le_self_add (by omega)).trans le_self_add)
theorem mul_le_pow_add (h : 99 ≤ R) (k) : 99 * TupleClosureAxioms R k ≤ TupleClosureAxioms R (k + 1) := (mat_101 (h.trans (le_iterate_bounded_step k R)) le_rfl).trans (map_coeff_fixed k).le
theorem sum_le_tuple_bound {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ TupleClosureAxioms R (k + 1)) : ∑ s, f s ≤ TupleClosureAxioms R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((mat_101 (by simpa using (mat_101 c c).trans (ackermann_iterate_bound k)) le_rfl).trans (map_coeff_fixed _).le)
theorem tuple_scale_growth (h : ContainsSpecialLinear_1 R) : 99 ≤ R ∧ R ≤ TupleClosureAxioms R 30 ∧ CompatibleLevelOperators R 3 ≤ TupleClosureAxioms R 30 ∧ CompatibleLevelOperators R 5 ≤ TupleClosureAxioms R 30 ∧ CompatibleLevelOperators R 6 ≤ TupleClosureAxioms R 30 ∧ 99 * TupleClosureAxioms R 30 ≤ TupleClosureAxioms R 31 ∧
    99 * TupleClosureAxioms R 31 ≤ TupleClosureAxioms R 32 ∧ 99 * TupleClosureAxioms R 32 ≤ TupleClosureAxioms R 33 :=
  have a := lower_bound_of_contains_special_linear h
  have b : TupleClosureAxioms R 2 ≤ TupleClosureAxioms R 30 := iterate_le_iterate_of_le (by omega) R
  ⟨a, le_iterate_bounded_step _ _, (bound_of_large_radius a).trans b, (bound_of_large_radius a).trans b, (bound_of_large_radius a).trans b, mul_le_pow_add a _, mul_le_pow_add a _, mul_le_pow_add a _⟩

open Polynomial in
theorem exists_residue_lift {a : ℂ} (h : is_dependent_over_set R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : period_coordinate_list.PolynomialIdeal_4.AdicLocalMap p ι)
    (c : TupleClosureAxioms R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.ValuedSubfields_1.arithmetic_valuation_condition_holds R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ TupleClosureAxioms R j := fun j => r.trans (le_iterate_bounded_step j R)
  have h1 : is_dependent_over_set (TupleClosureAxioms R 5) (R.factorial * a) := iterate_tuple_closure 4 1 ▸ dependent_mul (by
    simpa using exists_int_eq_coordinate (K := ℂ) (c := R.factorial) (R := TupleClosureAxioms R 1) (by simpa using (is_unit_factorial_of_le_1 R).trans (ackermann_iterate_bound 0)) (one_le_two.trans (r' 1))) (is_dependent_over_set_mono_1 h (translated_subobject_le R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((le_iterate_bounded_step 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have exi_122 : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : is_dependent_over_set (TupleClosureAxioms R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := dependent_add_1 (is_dependent_over_set_mono_1 h1 (le_iterate_bounded_step 4 _)) (dependent_mul (exists_int_eq_coordinate (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (le_iterate_bounded_step 4 _))
    rw [iterate_tuple_closure, iterate_tuple_closure, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.ValuedSubfields_1.arithmetic_valuation_condition_holds _ _ (K.ValuedSubfields_1.dependent_inv h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.coordinate_derivative_of_simple_root ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ exi_122))))
theorem det_complexity_bound {P : transform_compatible n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, is_dependent_over_set R (P i j)) : is_dependent_over_set (TupleClosureAxioms R 12) P.det := by
  have r' := r.trans (le_iterate_bounded_step 4 R)
  rw [det_apply', ← iterate_tuple_closure 4 8]
  refine dependent_sum_of_card_le_1 (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (is_unit_factorial_of_le_1 R)).trans (ackermann_iterate_bound 7))
    fun σ _ => iterate_tuple_closure 4 4 ▸ dependent_mul (exists_int_eq_coordinate ?_ (one_le_two.trans r')) (dependent_finset_prod_1 (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem exists_local_entry_lifts (w : automorphic_norm_condition_1) {P : transform_compatible n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, is_dependent_over_set R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ TupleClosureAxioms R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ TupleClosureAxioms R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => TupleClosureAxioms R 13, sum_le_tuple_bound c fun _ => iterate_le_iterate_of_le (by omega) R, fun _ _ e => exists_residue_lift (a _ _) r (period_coordinate_list.PolynomialIdeal_4.exi_107 w e)⟩, _,
    (iterate_tuple_closure 13 12).le.trans (iterate_le_iterate_of_le (by omega) R), fun _ e => exists_residue_lift (K.ValuedSubfields_1.dependent_inv (det_complexity_bound c r a)) (r.trans (le_iterate_bounded_step _ _)) (period_coordinate_list.PolynomialIdeal_4.exi_107 w e)⟩

def polynomial_ideal_point_set_condition (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem exists_uniform_witt_matrix_lift (w : automorphic_norm_condition_1) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → polynomial_ideal_point_set_condition b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (witt_linear_map e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((period_coordinate_list.PolynomialIdeal_4.exi_107 w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (witt_linear_map e), ← map_mul, hu, map_one, one_mul]⟩
theorem scaled_filtration_matrix_cast (L : IntegralLieBracket n) : scaled_mul_mem_filtration L ℂ = (Int.castRingHom ℂ).mapMatrix (scaled_mul_mem_filtration L ℤ) := Matrix.ext fun _ _ => by simp [scaled_mul_mem_filtration]
theorem solve {L : IntegralLieBracket n} {x : complex_coordinate_condition n ℂ} (h : ∀ i, (scaled_mul_mem_filtration L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (scaled_mul_mem_filtration L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := mul_vec_entry_mem (M := (scaled_mul_mem_filtration L ℂ).adjugate) (fun i j => by rw [scaled_filtration_matrix_cast, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, scaled_filtration_matrix_cast, ← RingHom.map_det] at this
theorem det_form_ne_zero (σ : Std H) : (scaled_mul_mem_filtration H.L ℤ).det ≠ 0 := fun z => mul_ad_eq_zero_of_weights σ (by rw [determinant_eq_int_cast, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem ideal_point_of_projection_entries (σ : Std H) {J : Finset (Fin N)} {π} (a : ConvexCoordinateChart H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ antilinear_part_eq i = if i ∈ J then antilinear_part_eq i else 0) : polynomial_ideal_point_set_condition (CompatibleLevelOperators R 3) π := by
  refine ⟨_, det_form_ne_zero σ, le_of_add_le_left (valuation_det_le_mul_prod σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ antilinear_part_eq j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, antilinear_part_eq, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ antilinear_part_eq j ∈ hypersurface_complexity_bound_1 H := mem_of_orthogonal_vanishing σ fun y m => by rw [← a.r, pairing_eq_zero_of_mem σ m (single_mem_relation_submodule (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2, adjoint_eq_diagonal c, coeff_derivative_recurrence]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [projective_scaling_eq_zero_of_weight_zero σ c z]; exact zero_mem _
  have := congrFun ((hypersurface_scaling_eq c i).symm.trans ((a.affine_lie_morphism_of_torsion_fixed _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show antilinear_part_eq i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [bracket_eq_ad_mul_vec_1, coeff_derivative_recurrence], by simp]
include s₀
theorem ideal_point_of_normalized_entries (q : SurjectiveLieIntertwiner H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : polynomial_ideal_point_set_condition (CompatibleLevelOperators R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.stable_under_fiber_extension
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.exists_definable_point (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(exists_uniform_factorial_threshold q.σ).2, q.hm, fun i f => ⟨q.exists_definable_point (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.row_weight_eq_of_column_weight_eq (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.weight_ne_zero_of_entry_ne_zero z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem ideal_point_of_coordinate_chart (q : SurjectiveLieIntertwiner H H₀ Q) (d : polynomial_ideal_point_set_condition (CompatibleLevelOperators R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : ConvexCoordinateChart H₀.L (S * Q)) : polynomial_ideal_point_set_condition (CompatibleLevelOperators R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (det_form_ne_zero q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (valuation_det_le_mul_prod q.σ₀ s₀ h)).trans
    (norm_word_sum_le h (by omega))) d1).trans ((sq _).symm.trans_le (compatible_level_pow_le (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ antilinear_part_eq j) = S * ad H.L ℂ (antilinear_part_eq j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← bracket_eq_ad_mul_vec_1, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.affine_lie_morphism_of_torsion_fixed, ← mulVec_mulVec, q.exists_integral_commutator_expansion, mulVec_mulVec (antilinear_part_eq j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, bracket_eq_ad_mul_vec_1]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ antilinear_part_eq j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← dot_killing_mul_vec_eq_trace_2, ← smul_dotProduct, scaled_filtration_matrix_cast]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨scaled_mul_mem_filtration H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem effective_bound_of_prime_power_window {z : ℤ} (a : SeparatingRingProjections R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ TupleClosureAxioms R 3 :=
  (pow_le_span_bounded_monomials le_add_self (((a.exists_ring_maps_with_nilpotent_images (k := 2) h (by nlinarith)).trans (bound_of_large_radius h)).trans le_self_add)).trans (map_coeff_fixed 2).le
theorem exists_weight_separating_vector (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ TupleClosureAxioms R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (adjoint_mul_vec_eq_zero h ((index_le_size σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).fg_adjoin_and_is_transcendence_basis h (s.wt σ j k)).le h
  ⟨sum_le_tuple_bound s.1 fun t => (effective_bound_of_prime_power_window s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (iterate_le_iterate_of_le (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem exists_prime_threshold_for_weight_differences (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → InvariantPolynomialCorrespondence H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ TupleClosureAxioms R 30, ∀ t, sum_mul_map_sub_sum H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (sum_mul_map_sub_sum H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := adjoint_mul_vec_eq_zero h ((index_le_size σ).trans s.1) 3
  refine ⟨μ, TupleClosureAxioms R 3, iterate_le_iterate_of_le (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (sum_mul_map_sub_sum H ν t) fun k => by
    have w := fun i => ((pointed_extension_bound σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).norm_sq_mul_pow_le_sum_of_squares t.1
        have := (c o z).norm_sq_mul_pow_le_sum_of_squares t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [SeparatingRingProjections, sum_mul_map_sub_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := effective_bound_of_prime_power_window s h v
  generalize sum_mul_map_sub_sum H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine int_cast_ne_zero_of_nat_abs_lt q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end PolynomialMethods.growth_subalgebra
