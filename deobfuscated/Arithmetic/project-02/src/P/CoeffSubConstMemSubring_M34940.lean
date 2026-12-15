import P.ExistsUniformizerAvoidingOtherPrimes_M34305

noncomputable section
namespace w_arith.UniformTestBounds.IntegralFieldExtensions_5
open has_bounded_polynomial_representation.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem coeff_mul_mem_weight_filtration {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem prod_coeff_mem_weight_filtration_1 {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_mem_weight_filtration (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem coeff_sub_const_mem_subring {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem derivative_coeff_mem_subring {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L]

theorem relative_derivation_frame_estimate (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q) (hν : ν.IsMeromorphicUnitAtCusp) (d : Derivation K L L) (C : Isr_100 K L)
    (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) (k : ℕ) (η : L) (hη : relative_derivation_pair_condition W d k (C + ∑ j, field_range_le_of_ratios_generate (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ preserves_product_and_polynomial_of_approx W.toSubring f) (h_loc_2549 : ∀ n, D.coeff n ∈ W)
    (h_loc_14607 : W.valuation D.leadingCoeff = 1)
    (h_loc_10294 : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : AnalyticLocalSection K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.point_coordinate_condition W ⊤ ∧
      c.Num_100 W.toSubring Q ∧ subring_element_condition (c.ring W.toSubring) (η / c.log_abs_eq_neg_weight_mul_ord Q d ^ k) := by
  classical
  have hf := ν.tr
  have := finite_dimensional_adjoin_transcendental hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have eva_108 := hc.2.1
  have hlo_110 := hc.2.2.2.1
  have h_loc_9592 := hc.2.2.2.2.1
  have h_mem_1614 := hb.2.2.1
  clear hc hb
  obtain ⟨G, h_measurable_43, h_loc_8218, h_loc_7814⟩ := exists_monic_lift_of_integral h W hW hf hz
  have hQ := valuation_chart_of_transcendental h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at h_loc_14607
  have h_loc_18684 : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h_loc_14607, inv_one])
  obtain ⟨p, h_loc_5588⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have projection_intertwines_matrix : p.Monic := by
    rw [h_loc_5588]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [h_loc_5588]
    refine coeff_mul_mem_weight_filtration (coeff_mul_mem_weight_filtration (fun n => ?_) fun n => h_loc_2549 n)
      (prod_coeff_mem_weight_filtration_1 _ _ fun j _ => coeff_sub_const_mem_subring (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [h_loc_18684, W.zero_mem]
  let c : AnalyticLocalSection K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := section_val_C c p
  have h_ne_zero_277 : aeval f p ≠ 0 := fun e => hf ⟨p, projection_intertwines_matrix.ne_zero, e⟩
  have h_loc_24202 : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [h_loc_5588, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => h_ne_zero_277 (by rw [h_loc_24202, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => h_ne_zero_277 (by rw [h_loc_24202, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have h_loc_9226 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact coordinate_mem_generated_field (by simp)
  have h_mem_583 : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [h_loc_24202]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (algebra_map_mem_gen_1 (hR h_loc_18684)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (coordinate_mem_generated_field (Set.mem_insert _ _)) (algebra_map_mem_gen_1 (hR (hQ j).2)))) (h_loc_9226 R)
  have ten_101 : ∀ i : ℕ, B.gen ^ i ∈ preserves_product_and_polynomial_of_approx W.toSubring f := fun i => Subring.pow_mem _ hz i
  have h_le_8599 : ∀ y, y ∈ preserves_product_and_polynomial_of_approx W.toSubring f → y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f := fun y hy => ((h_loc_9592 y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => h_loc_10294 ▸ h_mem_583 R hR
  have h_loc_13472 : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    section_integrality_of_trace B R c rfl rfl (hdisc R hR) (fun i j => coordinate_condition_of_subfield_le hR le_rfl
      (finite_extension_fraction_field_bound h W hW hf (Subring.mul_mem _ (ten_101 _) (ten_101 _)))) hy
  have h_mem_2212 : ∀ y ∈ preserves_product_and_polynomial_of_approx W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    h_loc_13472 _ le_rfl y fun i => finite_extension_fraction_field_bound h W hW hf (Subring.mul_mem _ hy (ten_101 _))
  have h_mem_2189 : ∀ y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    h_loc_13472 _ le_top y fun i => trace_mem_simple_generated_ring h hf (Subring.mul_mem _ hy (h_le_8599 _ (ten_101 _)))
  have h_loc_13251 : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [transfer_of_surjective_reindexing, ← Polynomial.derivative_map, h_loc_7814, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => h_loc_13472 R hR _ fun i => by
      rw [h_loc_13251, trace_gen_pow_div_minpoly_derivative B i]
      split_ifs
      · simp
      · simp
  have h_mem_417 : c.val (derivative G) ∈ c.ring W.toSubring := aeval_aeval_mem_subring c (derivative_coeff_mem_subring h_loc_8218)
  have h_loc_14425 : c.val (derivative G) ≠ 0 := by
    rw [h_loc_13251]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have scaled_root_bound : c.val c.G = 0 := by
    change c.val G = 0
    rw [transfer_of_surjective_reindexing]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [h_loc_7814, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ exists_bounded_irreducible_cover W f, aeval f p ∈ V.V := fun V hV => ((h_mem_1614 V).2.2.2 f hV).2 p |>.2 hpW
  have com_102 : ∀ x : L, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) →
      (∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (PadicComplexValuation K L), ∀ P : PadicComplexValuation K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(finite_valuation_ne_one h_ne_zero_277).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : PadicComplexValuation K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.valuation_pow_degree_le_of_total_degree_le x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
      refine (h_loc_9592 _).2 ⟨(hlo_110 _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (valuation_aeval_le_one_of_le_one_1 P hP p) hP1
        have h1 : 0 < P.valuation_pow_degree_le_of_total_degree_le (aeval f p) := (P.valuation_factor_pos_of_finite h_ne_zero_277).2 hpP
        have h2 : (-P.valuation_pow_degree_le_of_total_degree_le x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.valuation_pow_degree_le_of_total_degree_le x).toNat) (hS P hP1)
        rw [← P.valuation_exponent_nonneg, P.valuation_exponent_mul (pow_ne_zero _ h_ne_zero_277) hx0, ← zpow_natCast, P.valuation_exponent_zpow_1]
        have h3 : ((-P.valuation_pow_degree_le_of_total_degree_le x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.valuation_pow_degree_le_of_total_degree_le x ≤ ((-P.valuation_pow_degree_le_of_total_degree_le x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_ne_zero_277, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (h_mem_2212 _ hy) (Subring.pow_mem _ (h_loc_9226 _) _)
  have hreg : ∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine gen_mono_of_span_le.2 ⟨fun a _ => valuation_algebra_map_le_one_3 P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (hlo_110 _).1 (h_le_8599 _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have h_ne_zero_1196 : d f ≠ 0 := shifted_factor_product_ne_zero hd hf
  have h_loc_8956 : ∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := exists_uniformizer_avoiding_other_primes h hf P hP
    have h_loc_24226 := derivative_ratio_mem_ring c d h_ne_zero_1196 scaled_root_bound h_loc_14425 (hg'inv ⊤ le_top) w (h_mem_2189 w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ h_ne_zero_1196).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ h_loc_24226)
    have h2 := (valuation_derivative_uniformizer_1 hd P hw1).2
    exact le_antisymm (linear_map_bracket_condition d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [h_loc_24202, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).from_spec_eval_of_is_affine_open (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (valuation_algebra_map_le_one_3 _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (valuation_algebra_map_le_one_3 _ _) (valuation_aeval_le_one_of_le_one_1 _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨vanish_of_mul_vec_eq_zero, hV0⟩ := eva_108
  have h_ne_zero_1090 : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 vanish_of_mul_vec_eq_zero hV0
  have hlt_103 : η ≠ 0 := fun e => h_ne_zero_1090 (by rw [e, zero_div])
  have h_mem_840 : ∀ V ∈ exists_bounded_irreducible_cover W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have h_loc_19353 : ∀ P : PadicComplexValuation K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.valuation_pow_degree_le_of_total_degree_le η = k * P.valuation_pow_degree_le_of_total_degree_le (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have transformed_vector_eigenvalue : P.valuation_pow_degree_le_of_total_degree_le (d f) = P.valuation_pow_degree_le_of_total_degree_le (d P.u) := by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h_loc_8956 P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_1196)]
    have h_loc_17390 : P.valuation_pow_degree_le_of_total_degree_le (η / d f ^ k) = 0 := by
      have := congrArg P.valuation_pow_degree_le_of_total_degree_le e
      rw [P.valuation_exponent_mul h_ne_zero_1090 (zpow_ne_zero _ h_ne_zero_1196), P.valuation_exponent_zpow_1, transformed_vector_eigenvalue, ho] at this
      linarith
    rw [P.valuation_eq_exp_neg_valuation_exponent h_ne_zero_1090, h_loc_17390, neg_zero, WithZero.exp_zero]
  have h_mem_1626 : η / d f ^ k ∈ c.ring W.toSubring := com_102 _ (fun V hV => (h_mem_840 V hV).1)
    fun P hP hP1 => (h_loc_19353 P hP hP1).le
  have h_mem_141 : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := com_102 _ (fun V hV => (h_mem_840 V hV).2)
    fun P hP hP1 => by rw [map_inv₀, h_loc_19353 P hP hP1, inv_one]
  have exh_100 : c.log_abs_eq_neg_weight_mul_ord Q d = d f / c.val (derivative G) := by
    simp [AnalyticLocalSection.log_abs_eq_neg_weight_mul_ord, AnalyticLocalSection.alg_hom_eq_of_separable_pow, c]
  have e : η / c.log_abs_eq_neg_weight_mul_ord Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [exh_100, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have exists_weighted_homogeneous_monic_relation : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, h_loc_7814, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, projection_intertwines_matrix, rfl, ⟨hz, fun y hy => h_mem_2212 y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, h_measurable_43, exists_weighted_homogeneous_monic_relation, scaled_root_bound, htop, fun i j => ⟨h_loc_8218 i j, ?_⟩, hh ▸ h_ne_zero_277,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h_loc_14425, h_mem_417, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero h_ne_zero_1090 (pow_ne_zero _ h_loc_14425), Subring.mul_mem _ h_mem_1626 (Subring.pow_mem _ h_mem_417 _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ h_mem_141 (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end w_arith.UniformTestBounds.IntegralFieldExtensions_5
