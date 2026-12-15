module
public import P.ExistsGeometricBoundOfGenerators_M73864
public import P.NormalizedCoordinatesOfEigenmatrix_M89812
public import P.NumberFieldPrimeHypothesis_M34186
public import P.HeightAlgebraMap_M65979

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Module NumberField IsDedekindDomain Real
open scoped MatrixGroups Classical

namespace PrimeValuations.H

theorem paired_frame_bound_nonneg_1 {L : Type} [Field L] [NumberField L] {b : HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ w, 0 ≤ b w) : 0 ≤ paired_frame_bound_of_det b :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h w) (log_natCast_nonneg _)) (by positivity)

theorem reduction_of_canonical_height_hypotheses (W : weierstrass_reduction_condition_6) {L : Type} [Field L] [NumberField L] {p d : ℕ} (hp : p.Prime) (h : 37 ≤ p) (hd : d ≤ p) (j : L) :
    ∃ b : HeightOneSpectrum (𝓞 L) → ℝ, b.support.Finite ∧ (∀ w, 0 ≤ b w) ∧ paired_frame_bound_of_det b ≤ 10 * log p ^ 2 * (1 + cont_diff_and_polynomial_of_linear_generators p j) ∧
      ∀ w, ¬(w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧ w.valuation L j ≤ 1) →
        weighted_idempotent_presentation w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d) ≤ b w := by
  obtain ⟨e, a, -⟩ := W L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ weighted_idempotent_presentation w := fun w => Int.cast_nonneg (by linarith [(e w).1])
  let u (l : ℕ) (w : HeightOneSpectrum (𝓞 L)) : ℝ := if finite_place_order w (l : L) = 0 then 0 else weighted_idempotent_presentation w
  let v (w : HeightOneSpectrum (𝓞 L)) : ℝ := if finite_place_order w j < 0 ∧ finite_place_order w (6 * p : L) = 0 then weighted_idempotent_presentation w else 0
  have u0 : ∀ l w, 0 ≤ u l w := fun l w => ite_nonneg le_rfl (e0 w)
  have v0 : ∀ w, 0 ≤ v w := fun w => ite_nonneg (e0 w) le_rfl
  have transform_polynomial_pair : ∀ l, (u l).support.Finite := fun l => (dedekind_field_bound_holds L l).1.subset fun w k z => k (if_pos z)
  have subspace_discrepancy : v.support.Finite := (dedekind_field_bound_holds L j).1.subset fun w k z => k (if_neg fun t => t.1.ne z)
  have f1 := ((transform_polynomial_pair 2).union (transform_polynomial_pair 3)).subset (Function.support_add _ _)
  have f2 := ((transform_polynomial_pair p).union subspace_discrepancy).subset (Function.support_add _ _)
  have l1 : 1 ≤ log p := (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_three.le.trans (by norm_cast; omega))
  refine ⟨fun w => 3 * log p * (u 2 w + u 3 w + (u p w + v w)), (f1.union f2).subset
    ((Function.support_mul_subset_right _ _).trans (Function.support_add _ _)), fun w => mul_nonneg (by positivity)
      (by linarith [u0 2 w, u0 3 w, u0 p w, v0 w]), ?_, fun w n => ?_⟩
  · rw [paired_frame_bound_smul, finite_support_pair_bound f1 f2, finite_support_pair_bound (transform_polynomial_pair 2) (transform_polynomial_pair 3), finite_support_pair_bound (transform_polynomial_pair p) subspace_discrepancy, a 2 Nat.prime_two, a 3 Nat.prime_three, a p hp]
    have : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by norm_cast; omega)
    have : 0 ≤ cont_diff_and_polynomial_of_linear_generators p j := paired_frame_bound_nonneg_1 v0
    change _ * (_ + (_ + cont_diff_and_polynomial_of_linear_generators p j)) ≤ _
    nlinarith [mul_nonneg this (by linarith : 0 ≤ log p), mul_nonneg (mul_nonneg this (by linarith : 0 ≤ log p))
      (by linarith : 0 ≤ log p - 1)]
  rw [mul_comm]
  refine mul_le_mul ?_ ?_ (e0 w) (by positivity)
  · have : (2 : ℝ) ^ Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d ≤ p := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos ((Nat.log_anti_left one_lt_two (F.twisted_power_sum_prime w).two_le).trans
        (Nat.log_mono_right hd))).trans (Nat.pow_log_le_self 2 hp.ne_zero)
    have := log_le_log (by positivity) this
    rw [log_pow] at this
    nlinarith [log_two_gt_d9, (Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) d).cast_nonneg (α := ℝ)]
  · by_contra! k
    have t : ∀ l : ℕ, l ≠ 0 → u l w < weighted_idempotent_presentation w → w.valuation L l = 1 := fun l z k => by
      rw [transfer_of_surjective_reindexing (Nat.cast_ne_zero.2 z), show finite_place_order w (l : L) = 0 from by_contra fun n => k.ne (if_neg n)]; rfl
    have t2 : w.valuation L 2 = 1 := t 2 (by omega) (by linarith [u0 3 w, u0 p w, v0 w])
    have matrix_submodule_bound_combined : w.valuation L 3 = 1 := t 3 (by omega) (by linarith [u0 2 w, u0 p w, v0 w])
    have polynomial_criterion_of_valuation_reduction : w.valuation L (6 * p) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, t2, matrix_submodule_bound_combined, t p (by omega) (by linarith [u0 2 w, u0 3 w, v0 w])]
      simp
    refine n ⟨t2, matrix_submodule_bound_combined, polynomial_criterion_of_valuation_reduction, valuation_exponent_nonneg.1 (not_lt.1 fun z => ?_)⟩
    have : v w = weighted_idempotent_presentation w := if_pos ⟨z, by rw [finite_place_order, polynomial_criterion_of_valuation_reduction]; simp⟩
    linarith [u0 2 w, u0 3 w, u0 p w]

theorem prime_bound_of_weierstrass_reduction (W : weierstrass_reduction_condition_6) (E : Ext) (S : FilteredValuationUnit) (C : FilteredMatrixExpansion) (I : elliptic_descent_condition) (analytic_germ_over : dedekind_weierstrass_condition_5) (HasBoundedRelationComplexity : valuation_restriction_condition) (G : rational_matrix_bound_3) : number_field_prime_hypothesis_1 := by
  intro p _ K _ _ ι P φ j hp hj st ce hd fx
  have pp : p.Prime := Fact.out
  choose σ hσ using (E K ι).1
  choose Q definable_exists_finite_coefficient_data definable_determinant_product_equations using fun e => (C (σ e) P).1
  choose M hM using fun e => (((C (σ e) P).2 (Q e) st.cm (definable_exists_finite_coefficient_data e) (definable_determinant_product_equations e)).2 p pp.one_lt).imp fun _ k => k.1
  choose X hX using fun e => show ∃ X, (∀ Y, ¬PrescribedLocalFactors Y P.τ (Q e).τ) ∨ satisfies_hypersurface_equations X ∧ PrescribedLocalFactors X P.τ (Q e).τ by
    by_cases k : ∃ Y, PrescribedLocalFactors Y P.τ (Q e).τ
    · obtain ⟨Y, k⟩ := k
      obtain ⟨l, Z, a, b, rfl⟩ := exists_automorphism_determining_element k.1.ne'
      exact ⟨Z, .inr ⟨b, (prescribed_local_factors_smul_iff a).1 k⟩⟩
    · exact ⟨0, .inl (not_exists.1 k)⟩
  have pr : ∀ e, PrescribedLocalFactors (X e) P.τ (Q e).τ → satisfies_hypersurface_equations (X e) := fun e k => ((hX e).resolve_left (· _ k)).1
  choose q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun e B => show ∃ q > B, q.Prime ∧ (PrescribedLocalFactors (X e) P.τ (Q e).τ → ¬(p : ℤ) ∣ (X e).det →
      (X e).det = 1 ∨ ¬IsSquare ((X e).det : ZMod q)) by
    by_cases k : PrescribedLocalFactors (X e) P.τ (Q e).τ ∧ ¬(p : ℤ) ∣ (X e).det ∧ (X e).det ≠ 1
    · have a := Int.natAbs_of_nonneg k.1.1.le
      have := (ce ![P.τ, (Q e).τ, (Q e).τ] _ 1 _ (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩, Fin.forall_fin_two.2
        ⟨⟨_, map_modular_discriminant (hM e)⟩, _, map_modular_discriminant (hM e)⟩⟩) (pr e k.1) (fun l Y z => .of_mul_eq_one _
          (congrFun (congrFun z 0) 0).symm) (pr e k.1) k.1 ⟨by simp, by simp⟩ k.1).1
      rw [determinant_prime_free_part pp (a := 0) (n := (X e).det.natAbs) (by rw [pow_zero, one_mul, a])
        (mt Int.natCast_dvd.2 k.2.1)] at this
      exact (exists_prime_gt_not_is_square this (fun z => k.2.2 (by rw [← a, z]; rfl)) B).imp fun q t => ⟨t.1, t.2.1, fun _ _ => .inr (a ▸ t.2.2)⟩
    · exact (Nat.exists_infinite_primes (B + 1)).imp fun q t => ⟨t.1, t.2, fun a b => .inl (by tauto)⟩
  obtain ⟨le_one_sub_inv_mul, h4⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.1
  obtain ⟨iterate_ack_le_higher_ack, abv_100⟩ := (E K ι).2 _ fun s k => ((fx s).1 k).2.2
  have embed_doubled_index : ∀ (e : K →+* ℂ) x, IsIntegral ℚ (e x) := fun e x => (Algebra.IsIntegral.isIntegral x).map e.toRatAlgHom
  obtain ⟨L, _, _, _, κ, hκ⟩ := exists_galois_number_field_containing (T := (⋃ e : K →+* ℂ, Set.range fun i => e (finBasis ℚ K i)) ∪
      ⋃ N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)), {z | z ^ N = 1} ∪ P.x N '' {a | a ≠ 0})
    ((Set.finite_iUnion fun e => Set.finite_range _).union ((Set.finite_Ioc _ _).biUnion fun N n =>
      have : NeZero N := ⟨by have := n.1; omega⟩
      ((Polynomial.nthRoots N (1 : ℂ)).finite_toSet.subset fun z k =>
        (Polynomial.mem_nthRoots (NeZero.pos N)).2 k).union ((Set.toFinite _).image _))) (by
      simp only [Set.mem_union, Set.mem_iUnion]
      rintro z (⟨e, i, rfl⟩ | ⟨N, n, k | ⟨a, k, rfl⟩⟩)
      exacts [embed_doubled_index _ _, .of_pow (one_pos.trans n.1) (by rw [show z ^ N = 1 from k]; exact isIntegral_one), coordinate_valuation_le_one S (h4 ▸ embed_doubled_index _ _) n.1 k])
  choose f hf using fun e : K →+* ℂ => show ∃ f : K →+* L, ∀ x, κ (f x) = e x from
    ⟨κ.rangeRestrictFieldEquiv.symm.toRingHom.comp (e.codRestrict κ.fieldRange fun x => by
      rw [← (finBasis ℚ K).sum_repr x, map_sum]
      exact sum_mem fun i _ => map_rat_smul e _ _ ▸ SubfieldClass.qsmul_mem _ _
        (hκ _ (.inl (Set.mem_iUnion.2 ⟨e, i, rfl⟩)))),
      fun x => congrArg Subtype.val (κ.rangeRestrictFieldEquiv.apply_symm_apply _)⟩
  let _ := (f ι).toAlgebra
  have integer_ring_criterion_of_saturation : ∀ e, κ (f e le_one_sub_inv_mul) = (Q e).c₄ := fun e => by rw [hf, ← hσ, h4, definable_exists_finite_coefficient_data]
  have valuation_extension_of_approximation : ∀ e, κ (f e iterate_ack_le_higher_ack) = (Q e).c₆ := fun e => by rw [hf, ← hσ, abv_100, definable_determinant_product_equations]
  have tensor_valuation_bound : j = le_one_sub_inv_mul ^ 3 := ι.injective (by rw [hj, map_pow, h4, j_invariant_eq_lambda])
  have eventually_one_le_weighted_norm_sq : ∀ e, f e le_one_sub_inv_mul ^ 3 - 1728 = f e iterate_ack_le_higher_ack ^ 2 := fun e => κ.injective (by
    rw [map_sub, map_pow, map_pow, integer_ring_criterion_of_saturation, valuation_extension_of_approximation, ← j_invariant_eq_lambda, map_ofNat, modular_discriminant_sub_eq_sq])
  let PairedRepresentationBounds (w : HeightOneSpectrum (𝓞 L)) := w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L (6 * p) = 1 ∧
    w.valuation L (f ι j) ≤ 1
  have le_mul_pow_succ_of_div_le : ∀ w, PairedRepresentationBounds w → w.valuation L (f ι le_one_sub_inv_mul) ≤ 1 := fun w g => by
    have := g.2.2.2
    rwa [tensor_valuation_bound, map_pow, map_pow, pow_le_one_iff three_ne_zero] at this
  choose t t0 t1 using fun w => show ∃ t, (t = le_one_sub_inv_mul ∨ t = iterate_ack_le_higher_ack) ∧ (PairedRepresentationBounds w → w.valuation L (f ι t) ≤ 1 ∧
      ∀ e (s : L ≃ₐ[ℚ] L), preserves_valuation_subring w s → (∀ x, s (f ι x) = f e x) →
        w.valuation L (f e le_one_sub_inv_mul - f ι le_one_sub_inv_mul) ≤ w.valuation L (f e t - f ι t) ∧
          w.valuation L (f e iterate_ack_le_higher_ack - f ι iterate_ack_le_higher_ack) ≤ w.valuation L (f e t - f ι t)) by
    by_cases g : PairedRepresentationBounds w
    · obtain ⟨b, c, k⟩ := exists_geometric_bound_of_generators _ g.1 g.2.1 (le_mul_pow_succ_of_div_le w g) (eventually_one_le_weighted_norm_sq ι)
      have k := fun e (s : L ≃ₐ[ℚ] L) (i : preserves_valuation_subring w s) (r : ∀ x, s (f ι x) = f e x) =>
        k _ _ (eventually_one_le_weighted_norm_sq e) (r _ ▸ i _ (le_mul_pow_succ_of_div_le w g)) (r _ ▸ i _ b)
      by_cases z : c <;> simp only [z, if_true, if_false] at k
      exacts [⟨_, .inl rfl, fun _ => ⟨le_mul_pow_succ_of_div_le w g, k⟩⟩, ⟨_, .inr rfl, fun _ => ⟨b, k⟩⟩]
    · exact ⟨_, .inl rfl, fun k => (g k).elim⟩
  have specializes_of_normalized_monomials := fun w (g : PairedRepresentationBounds w) e (s : L ≃ₐ[ℚ] L) (i : preserves_valuation_subring w s) => show ∃ ρ : ℂ ≃+* ℂ, (∀ x, ρ (κ x) = κ (s x)) ∧
      ∀ {Q' B ρ' Y}, Q' = Q e ∧ Y = X e ∨ Y = 0 → Bou_100 ρ' P Q' p B → ρ P.c₄ = Q'.c₄ → ρ P.c₆ = Q'.c₆ →
        LatticeSpanningWitness κ w ρ ρ' P Q' φ B Y from
    ((E L κ).1 (κ.comp s)).imp fun ρ r => ⟨r, fun {Q' B ρ' Y} z => by
      have z : PrescribedLocalFactors Y P.τ Q'.τ → Q' = Q e ∧ Y = X e := fun k => z.resolve_right fun u => k.1.ne' (by simp [u])
      obtain ⟨O, o⟩ := (W L).2.2.2 κ w
      obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ : ∃ n, 2 < q e n ∧ q e n ≤ q e (q e 2) ∧ w.valuation L (q e n) = 1 := by
        by_contra! k
        have m : ∀ n, w.valuation L (q e n) ≠ 1 → F.exists_nonzero_twisted_power_sum w = q e n := fun n k =>
          (Nat.prime_dvd_prime_iff_eq (F.twisted_power_sum_prime w) (definable_formula_exists_arrays e n)).1 ((F.nat_cast_mem_of_log_bound w _).1 (by_contra fun z =>
            k (by simpa using F.valuation_of_nonzero_constant_coeff w z)))
        exact (bracket_quadratic_form_le e (q e 2)).ne ((m _ (k 2 (bracket_quadratic_form_le e 2) (bracket_quadratic_form_le e _).le)).symm.trans (m _ (k _ ((bracket_quadratic_form_le e 2).trans (bracket_quadratic_form_le e _)) le_rfl)))
      have := Fact.mk (definable_formula_exists_arrays e n)
      have := power_growth_estimate_of_le_pow.trans (Finset.single_le_sum (f := fun e => q e (q e 2)) (fun _ _ => zero_le) (Finset.mem_univ e))
      exact con_101 (φ := φ) (X := Y) S C I hp ce st.cm (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact pr e k) o g.2.2.1
        (h4 ▸ hf ι le_one_sub_inv_mul ▸ (o _).1.2 (le_mul_pow_succ_of_div_le w g)) n1 polynomial_bound_by_sixth_power (fun k => by obtain ⟨rfl, rfl⟩ := z k; exact eva_104 e n k) (fun N k _ =>
          have m : N ∈ Set.Ioc 1 (p * ∑ e, q e (q e 2)) := by rcases k with rfl | rfl <;> constructor <;> nlinarith
          ⟨hκ _ (.inr (Set.mem_biUnion m (.inl (primitive_root_complex_parameter N).pow_eq_one))),
            fun a k => hκ _ (.inr (Set.mem_biUnion m (.inr ⟨a, k, rfl⟩)))⟩) i r⟩
  let PeriodGrowthBounds (w e) := PairedRepresentationBounds w ∧ f e (t w) - f ι (t w) ≠ 0 ∧ ∃ s, preserves_valuation_subring w s ∧ ∀ x, s (f ι x) = f e x
  let k (e w) : ℕ := if PeriodGrowthBounds w e then (finite_place_order w (f e (t w) - f ι (t w))).toNat else 0
  have shifted_commutator_sandwich_eq_zero : ∀ w e, PeriodGrowthBounds w e → 1 ≤ finite_place_order w (f e (t w) - f ι (t w)) := fun w e ⟨g, n, s, i, r⟩ =>
    valuation_factor_pos_of_finite n (r _ ▸ i _ (t1 w g).1)
  have kf : ∀ e, {w | PeriodGrowthBounds w e}.Finite := fun e => ((dedekind_field_bound_holds L (f e le_one_sub_inv_mul - f ι le_one_sub_inv_mul)).1.union
    (dedekind_field_bound_holds L (f e iterate_ack_le_higher_ack - f ι iterate_ack_le_higher_ack)).1).subset fun w c =>
      (t0 w).imp (fun z => (one_pos.trans_le (z ▸ shifted_commutator_sandwich_eq_zero w e c)).ne') fun z => (one_pos.trans_le (z ▸ shifted_commutator_sandwich_eq_zero w e c)).ne'
  have kf' : ∀ e, (fun w => (k e w : ℝ)).support.Finite := fun e => (kf e).subset fun w c =>
    by_contra fun n => c (Nat.cast_eq_zero.2 (if_neg n))
  obtain ⟨b, evr_100, blm_100, def_100, par_102⟩ := reduction_of_canonical_height_hypotheses W pp hp hd (f ι j)
  have pl := (W L).2.2.1 K
  have sf := (Set.Finite.biUnion (Finset.univ).finite_toSet fun e _ => kf' e).subset
    (Finset.support_sum Finset.univ fun e w => (k e w : ℝ))
  have := HasBoundedRelationComplexity L K (fun w => ∑ e, (k e w : ℝ) + b w) ((sf.union evr_100).subset (Function.support_add _ _)) fun w => by
    by_cases g : PairedRepresentationBounds w
    swap
    · exact .inl ((par_102 w g).trans (le_add_of_nonneg_left (by positivity)))
    have ex : ∀ s : L ≃ₐ[ℚ] L, ∃ e, ∀ x, s (f ι x) = f e x := fun s =>
      ⟨κ.comp ((s : L →+* L).comp (f ι)), fun x => κ.injective (by rw [hf]; rfl)⟩
    refine .inr ⟨f ι (t w), (t1 w g).1, fun s i z x => ?_, le_trans ?_ (le_add_of_nonneg_right (blm_100 w))⟩
    · obtain ⟨e, r⟩ := ex s
      have := (t1 w g).2 e s i r
      rw [← r (t w), z, sub_self, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero, sub_eq_zero,
        sub_eq_zero] at this
      obtain ⟨ρ, r1, r2⟩ := specializes_of_normalized_monomials w g e s i
      have a : ρ P.c₄ = P.c₄ := by rw [← h4, ← hf, r1, r, this.1]
      have a' : ρ P.c₆ = P.c₆ := by rw [← abv_100, ← hf, r1, r, this.2]
      exact κ.injective ((r1 _).symm.trans ((congrArg ρ (hf ι x)).trans (((fx ρ).2 ⟨(r2 (B := 1) (ρ' := .refl _) (.inr rfl)
        ⟨rfl, rfl, by simp, by simp⟩ a a').1 rfl, a, a'⟩ x).trans (hf ι x).symm)))
    · have : {t' | ∃ s, preserves_valuation_subring w s ∧ s (f ι (t w)) = t'} = (Finset.univ.filter fun e =>
          ∃ s, preserves_valuation_subring w s ∧ ∀ x, s (f ι x) = f e x).image fun e => f e (t w) := Set.ext fun y => by
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, i, z⟩ => (ex s).imp fun e r => ⟨⟨s, i, r⟩, (r _).symm.trans z⟩,
          fun ⟨e, ⟨s, i, r⟩, z⟩ => ⟨s, i, (r _).trans z⟩⟩
      rw [this, finsum_mem_coe_finset]
      refine (Finset.sum_le_sum fun y _ => Int.cast_le.2 (Int.self_le_toNat _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ((Finset.sum_le_sum fun e m => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)))
      by_cases z : f e (t w) - f ι (t w) = 0
      · simp [z, finite_place_order]
      · exact (congrArg Nat.cast (if_pos ⟨g, z, (Finset.mem_filter.1 m).2⟩)).ge
  rw [finite_support_pair_bound sf evr_100, paired_frame_bound_sum _ fun e _ => kf' e] at this
  refine this.trans (add_le_add ?_ (pl _ p j ▸ def_100))
  have analytic_at_of_local_condition := log_natCast_nonneg p
  have p0 : 0 ≤ cont_diff_and_polynomial_of_linear_generators p j := paired_frame_bound_nonneg_1 fun w => ite_nonneg (Int.cast_nonneg (by linarith [((W K).1 w).1])) le_rfl
  have h0 : 0 ≤ ht j := ht_nonneg_of_number_field j
  have one : ∀ e ε, 0 ≤ ε → AuxiliaryPolynomialBounds P.τ (Q e).τ (SmallRangeSequence φ (M e) (X e) P.τ (Q e).τ) ε → paired_frame_bound_of_det (fun w => (k e w : ℝ)) ≤
      577 * (10 ^ 40 * ε * (2 * (ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j))) := fun e ε e0 ⟨i, y, n, T, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, triple_mul_le_cube⟩ => by
    have : Nonempty DifferentialGeneratingSystem := ⟨P⟩
    choose! g R r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison using fun w (c : PeriodGrowthBounds w e) => show ∃ (g : SL(2, ℤ)) (R : DifferentialGeneratingSystem), _ from c.2.2.elim fun s r => (specializes_of_normalized_monomials w c.1 e s r.1).elim fun ρ z =>
      (z.2 (.inl ⟨rfl, rfl⟩) (hM e) (by rw [← h4, ← hf, z.1, r.2, integer_ring_criterion_of_saturation]) (by rw [← abv_100, ← hf, z.1, r.2, valuation_extension_of_approximation])).2
        ((fx (ρ.trans (σ e).symm)).1 fun x => (σ e).symm_apply_eq (x := ρ (ι x)) |>.2 (by rw [hσ, ← hf, z.1, r.2, hf])).1 fun u => c.2.1 (sub_eq_zero.2
          (κ.injective (by
            rcases t0 w with v | v <;> rw [v, hf ι]
            exacts [(integer_ring_criterion_of_saturation e).trans ((congrArg Prod.fst u).trans h4.symm), (valuation_extension_of_approximation e).trans ((congrArg Prod.snd u).trans abv_100.symm)])))
    let s (U : Sub p) (w) : Finset DifferentialGeneratingSystem := if PeriodGrowthBounds w e ∧ dist_le_of_rare_residue_error p (g w).1 ∈ U then {R w} else ∅
    have sf : ∀ U ∈ T, (fun w => ∑ Q ∈ s U w, (lo y U P.τ Q.τ * k e w : ℝ)).support.Finite := fun U _ =>
      (kf' e).subset fun w c z => c (by simp [show (k e w : ℝ) = 0 from z])
    refine le_of_mul_le_mul_left (a := (n : ℝ)) ?_ (Nat.cast_pos.2 n1)
    rw [← paired_frame_bound_smul]
    refine (F.frame_bound_mono (fun _ => by positivity) (fun w => ?_) ((T.finite_toSet.biUnion sf).subset
      (Finset.support_sum T _))).trans ?_
    · by_cases c : PeriodGrowthBounds w e
      · obtain ⟨U, u, m⟩ := triple_mul_le_cube _ (polynomial_comparison w c)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) u)
        rw [show s U w = {R w} from if_pos ⟨c, m⟩, Finset.sum_singleton, r1 w c]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_lower_threshold_of_det_bound st.cm (prescribed_local_factors_smul_2 _ _) (fun z => (polynomial_comparison w c).1 (by simp [z])) m
          (lt_of_pow_lt_pow_left₀ 4 zero_le ((power_growth_estimate_of_le_pow.trans polynomial_bound_by_sixth_power).trans_lt (Nat.pow_lt_pow_right pp.one_lt ?_)))
          (by rw [(g w).2, mul_one, ← pow_mul]; exact_mod_cast power_growth_estimate_of_le_pow))) (by positivity)
        rcases (mixed_sum_le_cube U u).1.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      · rw [show k e w = 0 from if_neg c]; simp
    rw [paired_frame_bound_sum _ sf, mul_left_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun U u => ?_).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast eight_mul_sq_le_add_three_cube) (by positivity)))
    have hh : ∀ e, ht (f e j) = ht j := fun e => letI := (f e).toAlgebra; height_algebra_map j
    refine (G p i y U hp ((Nat.one_le_pow _ _ n1).trans power_growth_estimate_of_le_pow) polynomial_bound_by_sixth_power (mixed_sum_le_cube U u).1 L κ P.τ (Q e) (f ι j) (f e j)
      ((hf _ _).trans hj) (by rw [hf, ← hσ, hj, map_modular_discriminant (hM e)]) st.cm ((C _ P).2 _ st.cm (definable_exists_finite_coefficient_data e) (definable_determinant_product_equations e)).1 (s U)
      (fun w _ => k e w) fun w => ?_).trans (by
        rw [hh, hh, pl, pl, ← mul_assoc, mul_left_comm (n : ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mixed_sum_le_cube U u).2 (by positivity)) (by linarith [pow_nonneg analytic_at_of_local_condition 3])
          (by positivity) (by positivity))
    by_cases c : PeriodGrowthBounds w e ∧ dist_le_of_rare_residue_error p (g w).1 ∈ U
    swap
    · rw [show s U w = ∅ from if_neg c]; simp
    rw [show s U w = {R w} from if_pos c]
    obtain ⟨c, -⟩ := c
    obtain ⟨r, i, z⟩ := c.2.2
    have v := (t1 w c.1).2 e r i z
    have ke : (k e w : ℤ) = _ := (congrArg Nat.cast (if_pos c)).trans (Int.toNat_of_nonneg (zero_le_one.trans (shifted_commutator_sandwich_eq_zero w e c)))
    rw [transfer_of_surjective_reindexing c.2.1, ← ke, Valuation.map_sub_swap, Valuation.map_sub_swap _ (f e iterate_ack_le_higher_ack)] at v
    have ne : ((Q e).c₄, (Q e).c₆) ≠ ((R w).c₄, (R w).c₆) := fun u => c.2.1 (sub_eq_zero.2 (κ.injective (by
      rw [r2 w c, add_le_mul_add_div w c] at u
      rcases t0 w with v | v <;> rw [v, hf ι]
      exacts [(integer_ring_criterion_of_saturation e).trans ((congrArg Prod.fst u).trans h4.symm), (valuation_extension_of_approximation e).trans ((congrArg Prod.snd u).trans abv_100.symm)])))
    refine ⟨fun m => ne (by rw [Finset.mem_singleton.1 m]), by
      rw [Finset.coe_pair]
      rintro _ (rfl | rfl) _ (rfl | rfl) u
      exacts [rfl, (ne u).elim, (ne u.symm).elim, rfl], fun _ m => Finset.mem_singleton.1 m ▸
      ⟨by rw [finite_place_order, c.1.2.2.1]; simp, valuation_exponent_nonneg.2 c.1.2.2.2, valuation_exponent_nonneg.2 (by
        simpa [z] using Valuation.map_add_le _ (i _ c.1.2.2.2).le c.1.2.2.2), by exact_mod_cast ke ▸ shifted_commutator_sandwich_eq_zero w e c,
        ⟨_, by rw [map_sub, integer_ring_criterion_of_saturation e, hf, h4, r2 w c], v.1⟩, ⟨_, by rw [map_sub, valuation_extension_of_approximation e, hf, abv_100, add_le_mul_add_div w c], v.2⟩, mul_pow_add_sq_le w c⟩⟩
  have theta_auxiliary_polynomial_bound : 0 < exists_integral_regular_representation φ := rpow_pos_of_pos (Nat.cast_pos.2 pp.pos) _
  refine (Finset.sum_le_sum fun e _ => one e _ (by positivity)
    (exi_114 hp st.ne st.tr st.cm (hM e).2.2.1.ne_zero (hX e))).trans ?_
  simp only [← mul_ite_zero, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  have := mul_le_mul (div_le_div_of_nonneg_left (a := 50) (by norm_num) (by have := pp.pos; positivity)
    (rpow_le_rpow_of_exponent_le (x := p) (y := 1 / 80) (z := 1 / 12) (Nat.one_le_cast.2 pp.pos) (by norm_num)))
    (modular_complexity_of_degree_bound I analytic_germ_over hj st ce hd fx σ Q M X hσ hM hX) (by positivity) (by positivity)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a : 0 ≤ finrank ℚ K * (exists_integral_regular_representation φ)⁻¹ := by positivity
  have a' : 0 ≤ exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) * ((p : ℝ) ^ (1 / 80 : ℝ))⁻¹ := by positivity
  simp only [div_eq_mul_inv _ (exists_integral_regular_representation φ), div_eq_mul_inv _ ((p : ℝ) ^ (1 / 80 : ℝ))] at this ⊢
  linarith

end PrimeValuations.H
