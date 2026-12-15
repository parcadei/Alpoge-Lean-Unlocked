import P.ExistsComplexLatticeRealization_M71681

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open Function

namespace intermediate_field_valuation_condition_holds

open Polynomial

theorem polynomial_tail_expansion {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (g : R[X]) (x : Ω)
    (hx : x ≠ 0) (hg : aeval x g = 0) (j : ℕ) :
    IsIntegral R (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j < ·),
      algebraMap R Ω (g.coeff i) * x ^ (i - j)) := by
  set n := g.natDegree with hn
  set Y := ∑ i ∈ (Finset.range (n + 1)).filter (j < ·), algebraMap R Ω (g.coeff i) * x ^ (i - j)
    with hY
  let N : Submodule R Ω := Submodule.span R (Set.range fun m : Fin (n + 1) => x ^ (m : ℕ))
  have hmem : ∀ (a : R) (e : ℕ), e ≤ n → algebraMap R Ω a * x ^ e ∈ N := by
    intro a e he
    rw [← Algebra.smul_def]
    exact N.smul_mem a (Submodule.subset_span ⟨⟨e, Nat.lt_succ_of_le he⟩, rfl⟩)
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) Y ?_
  · intro h
    have h1 : (1 : Ω) ∈ N := by simpa using hmem 1 0 (Nat.zero_le _)
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro v wed_100
    induction wed_100 using Submodule.span_induction with
    | mem v wed_100 =>
      obtain ⟨m, rfl⟩ := wed_100
      simp only [smul_eq_mul]
      have hmn : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.isLt
      by_cases hm : j ≤ (m : ℕ)
      · set paired_coordinate_locus_1 := ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ j < i),
          algebraMap R Ω (g.coeff i) * x ^ (i + m - j) with hS2
        have key : x ^ j * (Y * x ^ (m : ℕ)) + x ^ j * paired_coordinate_locus_1 = x ^ (m : ℕ) * aeval x g := by
          rw [aeval_eq_sum_range, ← hn, Finset.mul_sum, hY, Finset.sum_mul, Finset.mul_sum,
            Finset.mul_sum,
            ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => j < i)]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hji : j < i := (Finset.mem_filter.mp hi).2
            rw [Algebra.smul_def,
              show x ^ i = x ^ j * x ^ (i - j) by rw [← pow_add, Nat.add_sub_cancel' hji.le]]
            ring
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Algebra.smul_def,
              show x ^ (i + m - j) = x ^ i * x ^ (m : ℕ) / x ^ j by
                rw [← pow_add, eq_div_iff (pow_ne_zero _ hx), ← pow_add]; congr 1; omega]
            field_simp
        rw [hg, mul_zero, ← mul_add, mul_eq_zero] at key
        have h_le_4947 : Y * x ^ (m : ℕ) = -paired_coordinate_locus_1 :=
          eq_neg_of_add_eq_zero_left (key.resolve_left (pow_ne_zero _ hx))
        rw [h_le_4947]
        refine N.neg_mem (N.sum_mem fun i hi => hmem _ _ ?_)
        have := (Finset.mem_filter.mp hi).2
        omega
      · rw [hY, Finset.sum_mul]
        refine N.sum_mem fun i hi => ?_
        have hi' := Finset.mem_filter.mp hi
        have combine_arithmetic_bounds : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'.1)
        rw [mul_assoc, ← pow_add]
        exact hmem _ _ (by omega)
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact N.add_mem ha hb
    | smul r a _ ha => rw [smul_comm]; exact N.smul_mem r ha


variable {k : Type} [Field k]

theorem factor_polynomial_tail {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (g : R[X]) (x : Ω) (m : ℕ)
    (hm : m + 1 ≤ g.natDegree) :
    ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m < ·),
        algebraMap R Ω (g.coeff i) * x ^ (i - m) =
      x * (algebraMap R Ω (g.coeff (m + 1)) +
        ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m + 1 < ·),
          algebraMap R Ω (g.coeff i) * x ^ (i - (m + 1))) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (g.natDegree + 1)).filter (m < ·))
    (fun i => m + 1 < i), Finset.filter_filter, mul_add, Finset.mul_sum, add_comm]
  congr 1
  · have h : ((Finset.range (g.natDegree + 1)).filter (m < ·)).filter (fun i => ¬ m + 1 < i) =
        {m + 1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [h, Finset.sum_singleton, Nat.add_sub_cancel_left, pow_one, mul_comm]
  · refine Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by omega, h.2⟩⟩) fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [show i - m = (i - (m + 1)) + 1 by omega, pow_succ]
    ring

theorem is_integral_residue_finite_place (u : field_extension_type k) (P : Ideal (finite_place_subring u)) [P.IsMaximal]
    (x : finite_place_subring u) : IsIntegral k (Ideal.Quotient.mk P x) := by
  let p := P.under (Algebra.adjoin k {u})
  have : p.IsMaximal := inferInstance
  let _ : Field (Algebra.adjoin k {u} ⧸ p) := Ideal.Quotient.field p
  have : Algebra.FiniteType k (Algebra.adjoin k {u}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton u)
  have : Algebra.FiniteType k (Algebra.adjoin k {u} ⧸ p) := inferInstance
  have : Module.Finite k (Algebra.adjoin k {u} ⧸ p) :=
    finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsIntegral k (Algebra.adjoin k {u} ⧸ p) := Algebra.IsIntegral.of_finite k _
  have : Algebra.IsIntegral k (finite_place_subring u ⧸ P) :=
    Algebra.IsIntegral.trans (Algebra.adjoin k {u} ⧸ p)
  exact Algebra.IsIntegral.isIntegral _

theorem exists_algebraic_representative_mod_maximal (u : field_extension_type k) (P : Ideal (finite_place_subring u)) [hP : P.IsMaximal]
    (x : finite_place_subring u) : ∃ c : finite_place_subring u, IsAlgebraic k c.1 ∧ x - c ∈ P := by
  have hint := is_integral_residue_finite_place u P x
  set f := minpoly k (Ideal.Quotient.mk P x) with hf
  have hfm : f.Monic := minpoly.monic hint
  have hfP : aeval x f ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, ← aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    exact minpoly.aeval k _
  set g := f.map (algebraMap k (field_extension_type k)) with hg
  have hgm : g.Monic := hfm.map _
  have scaled_root_bound : ∀ c ∈ g.roots, IsAlgebraic k c ∧ c ∈ finite_place_subring u := by
    intro c hc
    have hc0 : aeval c f = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hgm.ne_zero).mp hc
    have halg : IsAlgebraic k c := ⟨f, hfm.ne_zero, hc0⟩
    exact ⟨halg, (isAlgebraic_iff_isIntegral.mp halg).tower_top⟩
  have heval : (aeval x f : field_extension_type k) = (g.roots.map (fun c => x.1 - c)).prod := by
    have h1 : (aeval x f : field_extension_type k) = aeval x.1 f :=
      (aeval_algHom_apply (IsScalarTower.toAlgHom k (finite_place_subring u) (field_extension_type k)) x f).symm
    rw [h1, aeval_def, ← eval_map, ← hg, (IsAlgClosed.splits g).eval_eq_prod_roots,
      hgm.leadingCoeff, one_mul]
  by_contra eva_108
  push Not at eva_108
  let L : Multiset (finite_place_subring u) :=
    g.roots.attach.map (fun c => x - ⟨c.1, (scaled_root_bound c.1 c.2).2⟩)
  have height_bound_prod : L.prod = aeval x f := by
    apply Subtype.ext
    rw [heval]
    have := map_multiset_prod (finite_place_subring u).val L
    simp only [Subalgebra.coe_val] at this
    rw [this, Multiset.map_map]
    show (g.roots.attach.map (fun c => x.1 - c.1)).prod = _
    rw [Multiset.attach_map_val' _ (fun c => x.1 - c)]
  obtain ⟨y, hyL, h_loc_22316⟩ := (hP.isPrime.multiset_prod_mem_iff_exists_mem L).mp (height_bound_prod ▸ hfP)
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hyL
  exact eva_108 _ (scaled_root_bound c.1 c.2).1 h_loc_22316

theorem transcendental_parameter_or_inv (u : field_extension_type k) (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) :
    Transcendental k u := by
  have ht : Transcendental k (exists_complex_lattice_realization k) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) (field_extension_type k)).injective).mpr
      RatFunc.transcendental_X
  rcases hu with rfl | rfl
  · exact ht
  · exact fun h => ht (IsAlgebraic.inv_iff.mp h)

theorem rat_func_map_mem_adjoin (u : field_extension_type k) (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) (z : RatFunc k) :
    algebraMap (RatFunc k) (field_extension_type k) z ∈ IntermediateField.adjoin k {u} := by
  have ht : exists_complex_lattice_realization k ∈ IntermediateField.adjoin k {u} := by
    rcases hu with rfl | rfl
    · exact IntermediateField.mem_adjoin_simple_self k _
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k (exists_complex_lattice_realization k)⁻¹)
  have exists_mvpolynomial_of_bivariate : ∀ q : k[X], algebraMap (RatFunc k) (field_extension_type k) (algebraMap k[X] (RatFunc k) q) ∈
      IntermediateField.adjoin k {u} := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
      refine mul_mem ?_ (pow_mem ht n)
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ a
  rw [← RatFunc.num_div_denom z, map_div₀]
  exact div_mem (exists_mvpolynomial_of_bivariate _) (exists_mvpolynomial_of_bivariate _)

open IntermediateField.algebraAdjoinAdjoin in
theorem is_algebraic_over_adjoin_transcendence_basis (u : field_extension_type k) (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) (x : field_extension_type k) :
    IsAlgebraic (Algebra.adjoin k {u}) x := by
  let φ : RatFunc k →+* IntermediateField.adjoin k {u} :=
    (algebraMap (RatFunc k) (field_extension_type k)).codRestrict _ (rat_func_map_mem_adjoin u hu)
  let _ : Algebra (RatFunc k) (IntermediateField.adjoin k {u}) := φ.toAlgebra
  have : IsScalarTower (RatFunc k) (IntermediateField.adjoin k {u}) (field_extension_type k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : IsAlgebraic (IntermediateField.adjoin k {u}) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).extendScalars φ.injective
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {u}) (IntermediateField.adjoin k {u})
    (field_extension_type k)).mpr hE

theorem polynomial_relation_of_independent_subfamily (u : field_extension_type k) (hu : u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹) (P : Ideal (finite_place_subring u))
    (hP : P.IsMaximal) (x : field_extension_type k) :
    ∃ g : (finite_place_subring u)[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P := by
  classical
  let eval_det_mul_det_mem : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  let psi_cast_add : k[X] →+* Algebra.adjoin k {u} := (aeval eval_det_mul_det_mem).toRingHom
  have h_ne_zero_999 : ∀ q, (psi_cast_add q : field_extension_type k) = aeval u q := fun q => Polynomial.aeval_subalgebra_coe q _ _
  have hsurj : Function.Surjective psi_cast_add := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := ha
    exact ⟨q, Subtype.ext ((h_ne_zero_999 q).trans hq)⟩
  let ψ : k[X] →+* finite_place_subring u := (algebraMap (Algebra.adjoin k {u}) (finite_place_subring u)).comp psi_cast_add
  have hψ : ∀ q, (ψ q : field_extension_type k) = aeval u q := h_ne_zero_999
  obtain ⟨symmetric_shear_conjugation, h_ne_zero_540, h_arg_11803⟩ := is_algebraic_over_adjoin_transcendence_basis u hu x
  obtain ⟨G, hG⟩ := Polynomial.map_surjective psi_cast_add hsurj symmetric_shear_conjugation
  have h_loc_18931 : G ≠ 0 := by rintro rfl; exact h_ne_zero_540 (by simp [← hG])
  have h_ne_zero_1114 : aeval x (G.map ψ) = 0 := by
    rw [← Polynomial.map_map, hG, aeval_def, eval₂_map]; exact h_arg_11803
  have hc : G.content ≠ 0 := fun h => h_loc_18931 (Polynomial.content_eq_zero_iff.mp h)
  have h_loc_21421 : aeval x (G.primPart.map ψ) = 0 := by
    have h := h_ne_zero_1114
    rw [Polynomial.eq_C_content_mul_primPart G, Polynomial.map_mul, Polynomial.map_C, aeval_mul,
      aeval_C] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    show (ψ G.content : field_extension_type k) ≠ 0
    rw [hψ]
    exact fun h0 => transcendental_parameter_or_inv u hu ⟨_, hc, h0⟩
  refine ⟨G.primPart.map ψ, h_loc_21421, ?_⟩
  by_contra szp_100
  push Not at szp_100
  let p' := P.comap ψ
  have h_mem_2285 : ∀ j, G.primPart.coeff j ∈ p' := fun j => by
    have := szp_100 j; rwa [Polynomial.coeff_map] at this
  have h_ne_178 : p' ≠ ⊤ := fun h => hP.ne_top (by
    rw [Ideal.eq_top_iff_one]
    have : (1 : k[X]) ∈ p' := h ▸ Submodule.mem_top
    simpa [p'] using this)
  have hdvd : Polynomial.C (Submodule.IsPrincipal.generator p') ∣ G.primPart :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun j =>
      (Submodule.IsPrincipal.mem_iff_generator_dvd p').mp (h_mem_2285 j)
  have hunit := Polynomial.isPrimitive_primPart G _ hdvd
  exact h_ne_178 (Ideal.eq_top_of_isUnit_mem _ (Submodule.IsPrincipal.generator_mem p') hunit)

theorem different_condition_holds (u : field_extension_type k) (P : Ideal (finite_place_subring u)) (hP : P.IsMaximal)
    (exists_mvpolynomial_of_bivariate : ∀ x : field_extension_type k, ∃ g : (finite_place_subring u)[X], aeval x g = 0 ∧ ∃ j, g.coeff j ∉ P) :
    ∃ O : ValuationSubring (field_extension_type k), (∀ x, x ∈ O ↔ ∃ a b : finite_place_subring u, b ∉ P ∧ x * b = a) ∧
      ∀ x : finite_place_subring u, x.1 ∈ O.nonunits ↔ x ∈ P := by
  obtain ⟨O, h_mem_2040, h_loc_11310⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (finite_place_subring u).toSubring) (P : Ideal (finite_place_subring u)) hP.ne_top
  set v := O.valuation with wed_100
  have hS : ∀ a : finite_place_subring u, v a.1 ≤ 1 := fun a => (O.valuation_le_one_iff _).mpr (h_mem_2040 a.2)
  have h_mem_1051 : ∀ a ∈ P, v a.1 < 1 := fun a ha => O.mem_nonunits_iff.mp (h_loc_11310 ⟨a, ha, rfl⟩)
  have hunit : ∀ a : finite_place_subring u, a ∉ P → v a.1 = 1 := by
    intro a ha
    obtain ⟨b, c, hc, hbc⟩ := hP.exists_inv ha
    have h1 : v b.1 * v a.1 = 1 := by
      rw [← map_mul, show b.1 * a.1 = 1 - c.1 by
        rw [eq_sub_iff_add_eq]; exact congrArg Subtype.val hbc]
      exact Valuation.map_one_sub_of_lt _ (h_mem_1051 c hc)
    refine le_antisymm (hS a) (not_lt.mp fun hlt => ?_)
    have : v b.1 * v a.1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_left (hS b) _) (by rwa [one_mul])
    exact this.ne h1
  have h_mem_2308 : ∀ z : field_extension_type k, IsIntegral (finite_place_subring u) z → z ∈ finite_place_subring u := fun z hz =>
    isIntegral_trans z hz
  refine ⟨O, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, fun hx => h_loc_11310 ⟨x, hx, rfl⟩⟩⟩
  rotate_left
  · rintro ⟨a, b, hb, hxb⟩
    have h := hS a
    rw [← hxb, map_mul, hunit b hb, mul_one] at h
    exact (O.valuation_le_one_iff x).mp h
  · by_contra hxP
    have := O.mem_nonunits_iff.mp hx
    rw [hunit x hxP] at this
    exact lt_irrefl _ this
  by_cases hx0 : x = 0
  · exact ⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp [hx0]⟩
  have hvx : v x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
  obtain ⟨symmetric_shear_conjugation, hg0, eventually_eq_of_equal_invariants, hj0⟩ := exists_mvpolynomial_of_bivariate x
  set g := X * symmetric_shear_conjugation with hg
  have hgx : aeval x g = 0 := by simp [hg, hg0]
  have h_ne_zero_181 : g.coeff (eventually_eq_of_equal_invariants + 1) ∉ P := by rwa [hg, coeff_X_mul]
  have h_mem_784 : g.coeff 0 ∈ P := by simp [hg]
  classical
  set n := g.natDegree with hn
  set J := (Finset.range (n + 1)).filter (fun i => g.coeff i ∉ P) with blo_104
  have h_loc_4412 : J.Nonempty := ⟨eventually_eq_of_equal_invariants + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_natDegree_of_ne_zero fun h => h_ne_zero_181 (h ▸ P.zero_mem))), h_ne_zero_181⟩⟩
  have h_mem_362 := Finset.mem_filter.mp (J.max'_mem h_loc_4412)
  have h_loc_11385 : ∀ i ∈ Finset.range (n + 1), J.max' h_loc_4412 < i → g.coeff i ∈ P := by
    intro i hi hji
    by_contra h
    exact (not_lt.mpr (J.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩))) hji
  have h_loc_21538 : J.max' h_loc_4412 ≠ 0 := fun h => h_mem_362.2 (h ▸ h_mem_784)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h_loc_21538
  rw [hm] at h_mem_362 h_loc_11385
  have hmn : m + 1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp h_mem_362.1)
  let y : finite_place_subring u := ⟨_, h_mem_2308 _ (polynomial_tail_expansion g x hx0 hgx (m + 1))⟩
  let t : finite_place_subring u := ⟨_, h_mem_2308 _ (polynomial_tail_expansion g x hx0 hgx m)⟩
  have h_loc_22316 : y ∈ P := by
    by_contra h_loc_22316
    have h1 := hunit y h_loc_22316
    have : v y.1 < 1 := by
      change v (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (m + 1 < ·),
        algebraMap (finite_place_subring u) (field_extension_type k) (g.coeff i) * x ^ (i - (m + 1))) < 1
      refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      rw [map_mul, map_pow]
      calc v (algebraMap (finite_place_subring u) (field_extension_type k) (g.coeff i)) * v x ^ (i - (m + 1))
          ≤ v (algebraMap (finite_place_subring u) (field_extension_type k) (g.coeff i)) * 1 :=
            mul_le_mul_right (pow_le_one' hvx _) _
        _ < 1 := by
            rw [mul_one]
            exact h_mem_1051 _ (h_loc_11385 i hi'.1 (Nat.succ_eq_add_one m ▸ hi'.2))
    exact this.ne h1
  have h_le_4639 : g.coeff (m + 1) + y ∉ P := fun h => h_mem_362.2 (by simpa using P.sub_mem h h_loc_22316)
  refine ⟨t, g.coeff (m + 1) + y, h_le_4639, ?_⟩
  show x * ((g.coeff (m + 1) : field_extension_type k) + y.1) = t.1
  exact (factor_polynomial_tail g x m hmn).symm

end intermediate_field_valuation_condition_holds

theorem intermediate_field_valuation_condition_holds : valuation_subring_localization_spec := by
  intro k _ u P hu hP
  exact ⟨intermediate_field_valuation_condition_holds.exists_algebraic_representative_mod_maximal u P,
    intermediate_field_valuation_condition_holds.different_condition_holds u P hP (intermediate_field_valuation_condition_holds.polynomial_relation_of_independent_subfamily u hu P hP)⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
