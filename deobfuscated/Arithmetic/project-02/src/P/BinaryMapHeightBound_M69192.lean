import P.TransferOfSurjectiveReindexing_M21966

noncomputable section
namespace w_arith.UniformTestBounds.IntegralFieldExtensions_5
open has_bounded_polynomial_representation.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]

theorem positive_part_apply_2 {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem negative_part_apply_2 {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem binary_map_height_bound (h : AffineRatioCoverBounds) {t : L} (ht : Transcendental K t) (S : Finset (PadicComplexValuation K L)) (a : PadicComplexValuation K L → K) :
    ∃ y : L, ∀ P : PadicComplexValuation K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := finite_dimensional_adjoin_transcendental ht
  have hj := (h.exists_nonsingular_derivative_matrix K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * prime_matrix_condition_of_siegel_geometry K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (exists_monic_division_degree_bound K t)⁻.degree := by
    rw [degree_eq_finrank ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, field_range_le_of_ratios_generate R : Isr_100 K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (exists_monic_division_degree_bound K t)⁻) (n • (exists_monic_division_degree_bound K t)⁻ - ∑ R ∈ S, field_range_le_of_ratios_generate R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * prime_matrix_condition_of_siegel_geometry K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (valuation_algebra_map_le_one_3 P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, negative_part_apply_2]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (exists_monic_division_degree_bound K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, negative_part_apply_2, local_order_eq_valuation_exponent, max_eq_right (neg_nonpos.2 ((P.valuation_exponent_nonneg t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using mem_divisor_space_iff.1 hx P, fun h_loc_14536 => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (exists_monic_division_degree_bound K t)⁻ - ∑ R ∈ S, field_range_le_of_ratios_generate R : Isr_100 K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left h_loc_14536, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem positive_divisor_support_card_and_mem {t : L} (ht : Transcendental K t) (h1 : ∀ P : PadicComplexValuation K L, |P.valuation_pow_degree_le_of_total_degree_le t| ≤ 1) :
    (exists_monic_division_degree_bound K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (exists_monic_division_degree_bound K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (exists_monic_division_degree_bound K t)⁺.support ↔ 0 < P.valuation_pow_degree_le_of_total_degree_le t := fun P => by
    rw [Finsupp.mem_support_iff, positive_part_apply_2, local_order_eq_valuation_exponent]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.valuation_factor_pos_of_finite t0)⟩
  have e := positive_divisor_degree_eq_finrank ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [positive_part_apply_2, local_order_eq_valuation_exponent]
    omega] at e
  simpa using e

theorem exists_residue_field_basis (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W g Q) (hν : ν.IsMeromorphicUnitAtCusp) :
    ∃ z ∈ preserves_product_and_polynomial_of_approx W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), UniformSectionFrameBounds W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have h_loc_9592 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have h_mem_1614 := hb.2.2.1
  have h_ne_zero_1195 := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.exists_theta_mem_mul_with_smul_identity K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values := fun V => (h_mem_1614 V).1
  have trace_bound_of_entry_bounds : ∀ V ∈ exists_bounded_irreducible_cover W g, Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error g) := fun V hV => ((h_mem_1614 V).2.2.1 g).1 hV
  have hz := fun V hV => positive_divisor_support_card_and_mem (trace_bound_of_entry_bounds V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, int_109, hZc⟩ : ∃ Z : Finset (PolynomialIdentityWitness L W), (∀ b, b ∈ Z ↔ b.1 ∈ exists_bounded_irreducible_cover W g ∧ b.2.1 (b.1.dist_le_of_rare_residue_error g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (exists_monic_division_degree_bound (ResidueField W) (V.dist_le_of_rare_residue_error g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.dist_le_of_rare_residue_error g) = 1 := by
    intro b h_le_3292
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl h_le_3292)
    have h_loc_11090 : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b h_le_3292).1
    rw [b.1.red_sub hgV ((b.1.above a).2 h_loc_11090), b.1.map_algebra_map_eq_algebra_map_residue ⟨a, h_loc_11090⟩] at ho
    have tendsto_inv_pow_at_top_zero : residue W ⟨a, h_loc_11090⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.dist_le_of_rare_residue_error g - algebraMap _ _ (residue W ⟨a, h_loc_11090⟩) ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at ho
    have hlt := (b.2.valuation_factor_pos_of_finite n0).1 (by omega)
    have h1 := b.2.2.2 _ tendsto_inv_pow_at_top_zero
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : PolynomialIdentityWitness L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : PolynomialIdentityWitness L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : ValuationExtensionWithFrame L W, ∃ y : V.extended_coordinate_values, V ∈ exists_bounded_irreducible_cover W g → ∀ P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values, P.1 (V.dist_le_of_rare_residue_error g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : PolynomialIdentityWitness L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ exists_bounded_irreducible_cover W g
    · obtain ⟨y, hy⟩ := binary_map_height_bound h (trace_bound_of_entry_bounds V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : PolynomialIdentityWitness L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have h_le_2894 : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b h_le_3292
    have h1 := (hy b.1 (ν.on b h_le_3292) b.2 (hN b h_le_3292).le).2 (Finset.mem_union_right _ h_le_3292)
    have h2 : c b = 0 := ite_eq_right fun hm => ((int_109 b).1 hm).2.ne (hN b h_le_3292)
    exact (b.2.eval_eq_quadratic_remainder h1).trans h2
  obtain ⟨z, bounded_integral_weighted_coeff, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((h_ne_zero_1195 b).2 g).2.1.1 hgb).2).1)
    fun b h_le_3292 b' h_le_245 _ _ => by rw [h_le_2894 b h_le_3292, h_le_2894 b' h_le_245]
  refine ⟨z, bounded_integral_weighted_coeff, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, h_le_6652, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (int_109 b).1 h_le_6652
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((h_loc_9592 z).1 bounded_integral_weighted_coeff).2 _ hV
    have h_subset_92 : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (h_ne_zero_1195 b).1, ((h_ne_zero_1195 b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((h_ne_zero_1195 b).2 _).2.2.2 ⟨sub_mem hzV h_subset_92, ?_⟩, ha⟩
    rw [b.1.red_sub hzV h_subset_92, b.1.map_algebra_map_eq_algebra_map_residue, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ h_le_6652)

theorem exists_pow_mul_mem_subring (h : AffineRatioCoverBounds) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ preserves_product_and_polynomial_of_approx W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have hlo_110 := hc.2.2.2.1
  have h_loc_9592 := hc.2.2.2.2.1
  obtain ⟨coordinate_height_bound_one, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace coordinate_height_bound_one := (hc'.2.2.2.1 z).1 coordinate_height_bound_one
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have pair_eq_code_of_equality : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (PadicComplexValuation K L), ∀ P : PadicComplexValuation K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(finite_valuation_ne_one pair_eq_code_of_equality).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : PadicComplexValuation K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.valuation_pow_degree_le_of_total_degree_le z).toNat := ⟨_, rfl⟩
  refine ⟨n, (h_loc_9592 _).2 ⟨(hlo_110 _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact coordinate_height_bound_one P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.valuation_pow_degree_le_of_total_degree_le f := (P.valuation_factor_pos_of_finite pair_eq_code_of_equality).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.valuation_pow_degree_le_of_total_degree_le z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.valuation_pow_degree_le_of_total_degree_le z).toNat) (hS P hP1)
    rw [← P.valuation_exponent_nonneg, P.valuation_exponent_mul (pow_ne_zero _ pair_eq_code_of_equality) z0, ← zpow_natCast, P.valuation_exponent_zpow_1]
    have h3 : ((-P.valuation_pow_degree_le_of_total_degree_le z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.valuation_pow_degree_le_of_total_degree_le z ≤ ((-P.valuation_pow_degree_le_of_total_degree_le z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end w_arith.UniformTestBounds.IntegralFieldExtensions_5
