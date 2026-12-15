import P.ModelLiftingPrinciples_M58238
import P.MatrixSplittingConditions_M70414
import P.FieldRangeLeOfRatiosGenerate_M18525

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open PolynomialLinearAlgebra_1 NumberField Height Module IntermediateField IsLocalRing
open w_arith.PolynomialLinearAlgebra_1.Field (regular_at_laurent_place)
open scoped LaurentSeries

namespace is_admissible_scale_sequence

theorem exists_common_field_of_same_relations (F E E₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra F E]
    [Algebra F E₁] (w : E₁) : ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra F E') (_ : Algebra E E')
      (_ : Algebra E₁ E') (_ : IsScalarTower F E E') (_ : IsScalarTower F E₁ E') (l : E'), l ^ 12 = algebraMap E₁ E' w := by
  let φ : E₁ →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  obtain ⟨l, e⟩ := IsAlgClosed.exists_pow_nat_eq (φ w) (n := 12) (by norm_num)
  let T := adjoin E (insert l (Set.range (φ ∘ finBasis F E₁)))
  have : FiniteDimensional E T := finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  let ψ : E₁ →ₐ[F] T := φ.codRestrict (T.toSubalgebra.restrictScalars F) fun a => by
    rw [← (finBasis F E₁).sum_repr a, map_sum]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def, map_mul, φ.commutes]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (show _ ∈ T from subset_adjoin E _ (.inr ⟨i, rfl⟩))
  exact ⟨T, _, .of_module_finite E T, _, _, ψ.toAlgebra, inferInstance, .of_algHom ψ, ⟨l, subset_adjoin E _ (.inl rfl)⟩, Subtype.ext e⟩

theorem count_1 {F A κ : Type} [Field F] [CommRing A] [Field κ] [Algebra F A] [Algebra F κ] {I : Ideal A} (p : 0 < finrank F (A ⧸ I))
    {χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] κ} (i : Function.Injective χ) (h : ∀ i, ∀ f ∈ I, χ i f = 0) (ψ : A →ₐ[F] κ)
    (h' : ∀ f ∈ I, ψ f = 0) : ∃ i, χ i = ψ := by
  have := Module.finite_of_finrank_pos p
  have c : ∀ {a b : A →ₐ[F] κ} {u v}, Ideal.Quotient.liftₐ I a u = Ideal.Quotient.liftₐ I b v → a = b := fun e =>
    AlgHom.ext fun f => DFunLike.congr_fun e (Ideal.Quotient.mk I f)
  exact ((Function.Injective.bijective_of_nat_card_le (f := fun i => Ideal.Quotient.liftₐ I (χ i) (h i)) (fun _ _ e => i (c e))
    ((card_algHom_le_finrank F _ κ).trans (by simp))).2 (Ideal.Quotient.liftₐ I ψ h')).imp fun _ => c

theorem normalized_relation_descent {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] (i : K →+* L) (T : Subfield L) {S : Set K}
    (h : adjoin k S = ⊤) (a : ∀ c, i (algebraMap k K c) ∈ T) (b : ∀ f ∈ S, i f ∈ T) (f : K) : i f ∈ T :=
  (adjoin_le_iff (T := (T.comap i).toIntermediateField a)).2 b (h.ge trivial)

theorem pull {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) :
    ∃ r : regular_away_from_pole_algebra j →ₐ[k] K, ∀ a, j (r a) = a.1 ∧ regular_at_laurent_place j (r a) := by
  let T : Subalgebra k K := ⟨⟨⟨⟨{f | regular_at_laurent_place j f}, fun a b P u v => mul_mem (a P u v) (b P u v)⟩, fun P _ _ => one_mem P⟩,
    fun a b P u v => add_mem (a P u v) (b P u v), fun P _ _ => zero_mem P⟩, fun c _ u _ => u c⟩
  let e := T.equivMapOfInjective j j.injective
  have le : regular_away_from_pole_algebra j ≤ T.map j := Algebra.adjoin_le le_rfl
  exact ⟨T.val.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion le)), fun a =>
    ⟨congrArg Subtype.val (e.apply_symm_apply ⟨a.1, le a.2⟩), (e.symm _).2⟩⟩

theorem polynomial_reduction_of_local_bounds {k K : Type} [Field k] [Field K] [Algebra k K] {x y : K} (hx : finrank k⟮x⟯ K = 2) (hy : finrank k⟮y⟯ K = 3) :
    adjoin k {x, y} = ⊤ :=
  finrank_eq_one_iff_eq_top.1 (Nat.eq_one_of_dvd_coprimes (show Nat.Coprime 2 3 by norm_num)
    (hx ▸ finrank_dvd_of_le_left (adjoin.mono _ _ _ (by simp))) (hy ▸ finrank_dvd_of_le_left (adjoin.mono _ _ _ (by simp))))

open MvPolynomial in
theorem energy_gap_le_perturbed_norm_sq {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L] {x y : L} {a b : E} {H : ℝ}
    (e : y ^ 2 = x ^ 3 + algebraMap E L a * x + algebraMap E L b) (ha : logHeight₁ a ≤ H) (hb : logHeight₁ b ≤ H) :
    ∃ G : MvPolynomial (Fin 2) E, (G ≠ 0 ∧ aeval ![x, y] G = 0 ∧ G.totalDegree ≤ 3) ∧ bivariate_height_1 G ≤ 4 * H := by
  let m : Fin 4 → Fin 2 →₀ ℕ := ![.single 1 2, .single 0 3, .single 0 1, 0]
  let c : Fin 4 → E := ![-1, 1, a, b]
  have H0 := (zero_le_logHeight₁ a).trans ha
  have i : Function.Injective m := fun i j e => by
    have := congrArg Finsupp.degree e
    fin_cases i <;> fin_cases j <;> simp [m] at this ⊢
  have k : ∀ j, (∑ i, monomial (m i) (c i)).coeff (m j) = c j := fun j => by simp [i.eq_iff]
  refine ⟨∑ i, monomial (m i) (c i), ⟨fun z => by simpa [z, c] using k 1, by simp [Fin.sum_univ_four, aeval_monomial, m, c, e]; ring,
    totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans (by fin_cases i <;> simp [m])⟩, ?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.image m) (fun s u => ?_) fun _ _ _ => zero_le_logHeight₁ _).trans ?_
  · obtain ⟨j, -, u⟩ := Finset.mem_biUnion.1 (support_sum u)
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, (Finset.mem_singleton.1 (support_monomial_subset u)).symm⟩
  · rw [Finset.sum_image i.injOn, Finset.sum_congr rfl fun j _ => congrArg logHeight₁ (k j), Fin.sum_univ_four]
    simp [c, logHeight₁_neg]
    linarith

theorem ideal_height_bound_of_extension (hE : DenseRationalPlaceSystem.log_height_comp_algebra_map_eq_finrank_mul) {F : Type} (E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (hA : laurent_genus_condition 1 A) {I : Ideal A} {h H : ℝ} (D : sharp_mordell_bound_for_ideal_height 1 I h) (H0 : 0 ≤ H)
    (le : finrank ℚ F * 4000 + 12 * h ≤ H) : ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra F E') (_ : Algebra E E')
      (_ : IsScalarTower F E E') (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E') (x y : A) (a b : F) (l : E'), Function.Injective χ ∧
      (∀ i, ∀ f ∈ I, χ i f = 0) ∧ polynomial_variable_condition_1 2 x.1 ∧ polynomial_variable_condition_1 3 y.1 ∧ y ^ 2 = x ^ 3 + algebraMap F A a * x + algebraMap F A b ∧ l ≠ 0 ∧
      logHeight₁ (l ^ 4 * algebraMap F E' a) ≤ finrank F E' * H ∧ logHeight₁ (l ^ 6 * algebraMap F E' b) ≤ finrank F E' * H ∧
      ∀ i, logHeight₁ (l ^ 2 * χ i x) ≤ finrank F E' * H := by
  obtain ⟨g, x, y, a, b, hx, hy, e⟩ := exists_auxiliary_of_orbit_approximation hA
  obtain ⟨E₁, _, _, _, χ, μ, ν, c1, c2, d1, d2, d3, analytic_complexity_bound⟩ := D
  obtain ⟨w, wei_121, hw⟩ : ∃ w ≠ 0, ∀ i, logHeight₁ (field_range_le_of_ratios_generate x χ a b i / w) ≤ finrank F E₁ * H := by
    have z : ∀ i w, field_range_le_of_ratios_generate x χ a b i = 0 → logHeight₁ (field_range_le_of_ratios_generate x χ a b i / w) ≤ finrank F E₁ * H := fun i w z => by
      rw [z, zero_div, logHeight₁_zero]; positivity
    by_cases n : ∃ i, field_range_le_of_ratios_generate x χ a b i ≠ 0
    swap
    · exact ⟨1, one_ne_zero, fun i => z i 1 (by_contra fun u => n ⟨i, u⟩)⟩
    obtain ⟨i₀, n⟩ := n
    refine ⟨_, n, fun i => (eq_or_ne _ 0).elim (z i _) fun u => ?_⟩
    have := prime_parameter_growth_bound (k := 4000) (fun v => (d1 v).elim fun _ => And.left) (fun v => (d2 v).elim fun _ => And.left) d3
      (z := ![field_range_le_of_ratios_generate x χ a b i, field_range_le_of_ratios_generate x χ a b i₀]) (Fin.forall_fin_two.2 ⟨u, n⟩)
      (fun v => (d1 v).elim fun _ D => Fin.forall_fin_two.2 ⟨weighted_irreducibility_of_ratios g hx hy e D i, weighted_irreducibility_of_ratios g hx hy e D i₀⟩)
      fun v => (d2 v).elim fun _ D => Fin.forall_fin_two.2 ⟨weighted_irreducibility_of_ratios g hx hy e D i, weighted_irreducibility_of_ratios g hx hy e D i₀⟩
    rw [← finrank_mul_finrank ℚ F E₁, ← logHeight₁_div_eq_logHeight] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (finrank F E₁))]
  obtain ⟨E', _, _, _, _, _, _, _, l, hl⟩ := exists_common_field_of_same_relations F E E₁ (12 ^ 6 / w)
  have k : ∀ i (t : E') (n : ℕ), t ^ (n + 1) = algebraMap E₁ E' (field_range_le_of_ratios_generate x χ a b i) * l ^ 12 / 12 ^ 6 → logHeight₁ t ≤ finrank F E' * H :=
    fun i t n u => by
      have := hE E₁ E' _ ![field_range_le_of_ratios_generate x χ a b i / w, 1]
      rw [show algebraMap E₁ E' ∘ ![field_range_le_of_ratios_generate x χ a b i / w, 1] = ![t ^ (n + 1), 1] by
        ext j; fin_cases j <;> simp [u, hl, map_ofNat]; field_simp, ← logHeight₁_eq_logHeight, ← logHeight₁_eq_logHeight,
        logHeight₁_pow] at this
      rw [← finrank_mul_finrank F E₁ E']
      push_cast at this ⊢
      linarith [mul_le_mul_of_nonneg_left (hw i) (Nat.cast_nonneg (finrank E₁ E')), mul_nonneg n.cast_nonneg (zero_le_logHeight₁ t)]
  refine ⟨E', _, ‹_›, _, _, ‹_›, fun i => (IsScalarTower.toAlgHom F E₁ E').comp (χ i), x, y, a, b, l,
    fun i j u => c1 (AlgHom.ext fun f => (algebraMap E₁ E').injective (DFunLike.congr_fun u f)), fun i f u => by simp [c2 i f u],
    hx, hy, e, ne_zero_pow (n := 12) (by norm_num) (by simp [hl, wei_121]), k none _ 2 ?_, k (some none) _ 1 ?_,
    fun i => k (some (some i)) _ 5 ?_⟩ <;> simp [field_range_le_of_ratios_generate, map_ofNat, ← IsScalarTower.algebraMap_apply] <;> ring

end is_admissible_scale_sequence
open CyclicInvariantDivisor.is_admissible_scale_sequence

theorem dedekind_of_commutators (g : witt_homogeneous_certificate.ValuationChainHypotheses) (ope_100 : spectral_sharp_mordell_condition) : sharp_mordell_of_uniform_height := fun n hB d => by
  obtain ⟨B, hB⟩ := hB d
  refine ⟨3, 96 + 16000 * d + 48 * |B|, fun F E _ _ _ _ _ P σ S hd g1 good => ?_⟩
  obtain ⟨j, hj⟩ := (g.valuation_field_data F P.C).1 P.x
  obtain ⟨hA, I, hI, -, -, deg⟩ := g.field_property F P j hj
  have exi_145 := (ope_100 F P E).1 n σ
  obtain ⟨H, scaled_pairing_coeff_square_bound, H0, le⟩ : ∃ H, bound S (96 + 16000 * d + 48 * |B|) (96 + 16000 * d + 48 * |B|) (96 + 16000 * d + 48 * |B|) = 4 * H ∧
      0 ≤ H ∧ finrank ℚ F * 4000 + 12 * bound S (1 + 1) (1 + 1) B ≤ H := by
    have a : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have b : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
    refine ⟨_, (mul_div_cancel₀ _ four_ne_zero).symm, by unfold bound; positivity, ?_⟩
    have c := mul_nonneg (show (0 : ℝ) ≤ 16000 * d + 48 * |B| by positivity) (add_nonneg a b)
    unfold bound
    linarith [le_abs_self B, (Nat.cast_le.2 hd : (_ : ℝ) ≤ d)]
  obtain ⟨E', _, _, _, _, _, χ, x, y, a, b, l, c1, c2, hx, hy, e, analytic_at_of_local_condition, h1, h2, h3⟩ :=
    ideal_height_bound_of_extension g.rational_place_condition_3 E (g1 ▸ hA) (hB F P j I S hd g1 exi_145.symm hj hI good) H0 le
  have h_loc_20935 : (finrank E E' : ℝ) * (finrank F E * (4 * H)) = 4 * (finrank F E' * H) := by
    rw [← finrank_mul_finrank F E E']; push_cast; ring
  obtain ⟨r, hr⟩ := pull j
  obtain ⟨i, ist_101, ite_101, ite_102⟩ := g.integral_subfield_condition F E P.C σ.C σ.p σ.change
  obtain ⟨⟨C, p, hp⟩, ch⟩ := g.sharp_mordell_conjecture_holds_3 E E' σ.C
  obtain ⟨-, q, hq, -⟩ := ch C p hp
  obtain ⟨i', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := g.integral_subfield_condition E E' σ.C C p hp
  obtain ⟨admissible_weight_valuation_bound_1, -, -, W, hW⟩ := g.words' E' C
  have exists_coordinate_slice_degree_lt_three : ∀ y, p (q y).exists_balanced_affine_rescaling = y.exists_balanced_affine_rescaling := fun y => (hq y).ge rfl
  have m1 : ∀ y f, i' f ∈ (W (q y)).1 ↔ f ∈ localRing_1 y.exists_balanced_affine_rescaling := fun y f =>
    (SetLike.ext_iff.1 (hW (q y)) _).trans (exists_coordinate_slice_degree_lt_three y ▸ (tensor_valuation_bound _ f).1)
  have cs : ∀ c, i' (i (algebraMap F _ c)) = algebraMap E' _ (algebraMap F E' c) := fun c => by
    rw [ist_101, derivation_coordinate_eq_sum, ← IsScalarTower.algebraMap_apply F E E']
  have un : ∀ (k : ℕ) (f : C.field), algebraMap E' _ (l ^ k)⁻¹ * (algebraMap E' _ l ^ k * f) = f := fun k f => by
    rw [← map_pow, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero k analytic_at_of_local_condition), map_one, one_mul]
  have pole : algebraMap E' _ l ^ 2 * i' (i (r x)) ∉ (W (q σ.x)).1 := fun u => by
    have := mul_mem ((W (q σ.x)).2.1 (l ^ 2)⁻¹) u
    rw [un, m1, (ite_102 _ _).1, σ.point, ← hj.2, (hr x).1, hx.1] at this
    omega
  obtain ⟨G, extend_with_witnesses, G2⟩ := energy_gap_le_perturbed_norm_sq (x := algebraMap E' _ l ^ 2 * i' (i (r x))) (y := algebraMap E' _ l ^ 3 * i' (i (r y))) (by
    have := congrArg (fun f => i' (i (r f))) e
    simp only [map_add, map_mul, map_pow, AlgHom.commutes, cs] at this ⊢
    linear_combination algebraMap E' C.field l ^ 6 * this) h1 h2
  have sd := g.absolute_value_condition_24 F _ _ j (g.words' F P.C).2.2.1 hj.1
  refine ⟨E', C.field, _, ‹_›, _, _, _, i', _, G, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, ⟨top_le_iff.1 (deriv_eq_sub_base_value.ge.trans (adjoin_le_iff.2 (Set.range_subset_iff.2
    (normalized_relation_descent i' _ ite_101 (fun c => Subfield.subset_closure (.inl ⟨_, (derivation_coordinate_eq_sum c).symm⟩)) (Set.forall_mem_range.2 (normalized_relation_descent (i'.comp i) _
      (polynomial_reduction_of_local_bounds (sd _ 2 (hr x).2 ((hr x).1 ▸ hx.1) two_pos).2.1 (sd _ 3 (hr y).2 ((hr y).1 ▸ hy.1) three_pos).2.1)
      (fun c => Subfield.subset_closure (.inl ⟨_, (cs c).symm⟩)) ?_)))))), extend_with_witnesses⟩,
    fun u => pole ((admissible_weight_valuation_bound_1.2 _ u).elim fun c e => (show _ = _ * _ from e) ▸ (W _).2.1 c), by rwa [scaled_pairing_coeff_square_bound, h_loc_20935],
    fun z u => ⟨_, m1 z, ?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact (congrArg (· ∈ _) (un 2 _)).mp (mul_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩)) (Subfield.subset_closure (.inr ⟨0, rfl⟩)))
    · exact (congrArg (· ∈ _) (un 3 _)).mp (mul_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩)) (Subfield.subset_closure (.inr ⟨1, rfl⟩)))
  obtain rfl | ⟨k, rfl⟩ := u
  · exact .inl pole
  have δ : σ.p (σ.y k).exists_balanced_affine_rescaling ∈ P.Δ := σ.divisor.ge ⟨k, rfl⟩
  obtain ⟨U, dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas⟩ := (g.valuation_field_data F P.C).2.2 P.x
  have valuation_nat_cast_eq_one_of_ne_zero := (g.frobenius_lift_approximation E' C _ _ (hW (q (σ.y k)))).1
  have exists_invariant_of_bounded_degree := (W (q (σ.y k))).2.1
  replace m1 := m1 (σ.y k)
  generalize (W (q (σ.y k))).1 = V at valuation_nat_cast_eq_one_of_ne_zero exists_invariant_of_bounded_degree m1
  have weierstrass_invariants_and_torsion_mem : ∀ f, i' (i (r f)) ∈ V := fun f => by
    obtain ⟨s, s1, s2⟩ := (matrix_inv_and_det_derivative_formulas j hj).le f.2
    rw [m1, (ite_102 _ _).1, j.injective ((hr f).1.trans s2.symm)]
    exact ((g.sections' F _ P.C.hom U s1.1).2.1 s).1 s1 _ (dedekind_valuation_condition_1.ge fun z => P.off (z ▸ δ))
  let τ := (residue V).comp ((algebraMap E' _).codRestrict V exists_invariant_of_bounded_degree)
  let _ := (τ.comp (algebraMap F E')).toAlgebra
  obtain ⟨t, ht⟩ := count_1 (κ := ResidueField V) (k.pos.trans_eq (exi_145.trans deg.symm))
    (χ := fun t => AlgHom.comp ⟨τ, fun _ => rfl⟩ (χ t)) (fun s t u => c1 (AlgHom.ext fun f => τ.injective (DFunLike.congr_fun u f)))
    (fun t f u => (congrArg τ (c2 t f u)).trans τ.map_zero)
    ⟨(residue V).comp ((i'.comp (i.comp r)).codRestrict V weierstrass_invariants_and_torsion_mem), fun c => congrArg (residue V)
      (Subtype.ext ((congrArg (fun f => i' (i f)) (r.commutes c)).trans (cs c)))⟩ fun f u =>
    (residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff _).2 ((valuation_nat_cast_eq_one_of_ne_zero _).1 ((tensor_valuation_bound _ _).2.2 (exists_coordinate_slice_degree_lt_three _ ▸ (ite_102 _ _).2.2
      ((hI _ f (hr f).1).1 u _ δ)))))
  refine .inr ⟨_, ?_, (h3 t).trans (by rw [scaled_pairing_coeff_square_bound, h_loc_20935]; linarith [mul_nonneg (Nat.cast_nonneg (finrank F E')) H0])⟩
  have := (V.valuation_lt_one_iff _).1 ((residue_eq_zero_iff (⟨_, weierstrass_invariants_and_torsion_mem x⟩ - ⟨_, exists_invariant_of_bounded_degree (χ t x)⟩)).1
    ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun ht x).symm)))
  rw [Matrix.cons_val_zero, map_mul, ← map_pow, ← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (exists_invariant_of_bounded_degree _))).trans_lt this

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
