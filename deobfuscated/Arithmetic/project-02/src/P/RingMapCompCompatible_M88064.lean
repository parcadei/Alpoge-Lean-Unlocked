import P.ModelLiftingPrinciples_M30599
import P.LeadingCoeffMul_M54222

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance

open w_arith.PolynomialLinearAlgebra_1.Genus_1 (FixedPairDecomposition small)

variable {g n : ℕ}

private theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : CyclicInvariantDivisor R g n) :
    (M.map ρ).eval2_pderiv_sum_smul_map = ρ ∘ M.eval2_pderiv_sum_smul_map := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem cyclic_divisor_ext {R : Type} [CommRing R] {M M' : CyclicInvariantDivisor R g n} (h₁ : M.toFixedPairDecomposition = M'.toFixedPairDecomposition)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem aeval_comp_alg_hom {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem value_map_of_derivation_compatibility {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : value_1 (ρ ∘ p) (y.map ρ) = ρ (value_1 p y) := by
  unfold value_1
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem differential_generic_point_of_map {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : FixedPairDecomposition R g} {p : ℕ → R} (h : DifferentialGenericPoint (C.map ρ) (ρ ∘ p)) : DifferentialGenericPoint C p := by
  obtain ⟨h0, weight_difference_bound, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact weight_difference_bound j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← value_map_of_derivation_compatibility hρ, hm]
  exact hmul a b

private theorem forall_bounded_standard_monomials {N : ℕ} {co : Fin N → sta_100 n} (h : Set.range co = bounded_standard_monomials g n)
    {P : sta_100 n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ bounded_standard_monomials g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem inl_mem_bounded_standard {p : ℕ × ℤ} (hp : p ∈ Genus_1.bounded_standard_monomials g) : (Sum.inl p : sta_100 n) ∈ bounded_standard_monomials g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem inr_mem_bounded_standard (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : sta_100 n) ∈ bounded_standard_monomials g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem unit_ideal_iff_no_common_zero {R : Type} [CommRing R] {M : CyclicInvariantDivisor R g n} {ι : Type} {δ : ι → R}
    (h : M.pair_decomposition_condition δ) : (M.pair_decomposition_condition fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem pair_condition_iff_exists_ne_zero {L : Type} [Field L] {M : CyclicInvariantDivisor L g n} {ι : Type} {δ : ι → L}
    (h : M.pair_decomposition_condition δ) : (M.pair_decomposition_condition fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [unit_ideal_iff_no_common_zero h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem pair_condition_iff_exists_unit {O : Type} [CommRing O] [IsLocalRing O] {M : CyclicInvariantDivisor O g n} {ι : Type}
    {δ : ι → O} (h : M.pair_decomposition_condition δ) : (M.pair_decomposition_condition fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [unit_ideal_iff_no_common_zero h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure (ResidueField O))
      ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O))
    refine ⟨l, ?_⟩
    by_contra hu
    apply hl
    rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu), map_zero]
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (hl.map ρ).ne_zero⟩

private theorem cell_factorization_compatibility (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (finite_valuation_data : ResidueMetricCompatibility) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : CyclicInvariantDivisor L g n} (hM : M.theta_value_entry_nonvanishing) (hM' : M'.theta_value_entry_nonvanishing) (hN : M.RelatedMatrixImages) (hN' : M'.RelatedMatrixImages)
    (h_loc_11985 : M.card_mul_error_le = M'.card_mul_error_le) (height_bound_scaled_monomial : ∀ p ∈ bounded_standard_monomials g n, M.eval2_pderiv_sum_smul_map p = M'.eval2_pderiv_sum_smul_map p) : M = M' := by
  have hc : M.toFixedPairDecomposition = M'.toFixedPairDecomposition :=
    Genus_1.DerivationEmbeddingInvariance.PolynomialDegree.scaled_monomial_bound cells.specializes_to_endomorphism_polynomial.core_identity_2 cells.specializes_to_endomorphism_polynomial.relation hg hM.1 hM'.1 hN hN'
      h_loc_11985 fun p hp => height_bound_scaled_monomial (Sum.inl p) (inl_mem_bounded_standard hp)
  refine cyclic_divisor_ext hc (funext fun i => ?_)
  obtain ⟨-, h_mem_1423⟩ := finite_valuation_data L g M.toFixedPairDecomposition hM.1
  have hp' : DifferentialGenericPoint M.toFixedPairDecomposition (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((h_mem_1423 (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (height_bound_scaled_monomial (Sum.inr (i, j)) (inr_mem_bounded_standard i hj)).symm).symm

private theorem ring_map_comp_compatible {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : FixedPairDecomposition R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show FixedPairDecomposition.mk _ _ = FixedPairDecomposition.mk _ _
  congr 1

private theorem map_injective_1 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : FixedPairDecomposition R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨scalar_extension_condition_1, definable_polynomial_system⟩ := C
  obtain ⟨integer_index_set, specialize_bivariate_coeffs_2⟩ := D
  have hS : scalar_extension_condition_1 = integer_index_set := congrArg FixedPairDecomposition.card_mul_error_le h
  have hf : definable_polynomial_system = specialize_bivariate_coeffs_2 := by
    funext j
    ext n
    exact hρ (congrArg (fun E : FixedPairDecomposition R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem pair_decomposition_compatible_map (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : FixedPairDecomposition R g} (hs : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : FixedPairDecomposition R g} (h : C.pair_decomposition_compatible_1 S b D) : (C.map ρ).pair_decomposition_compatible_1 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, is_unit_of_matrix_base_change, -⟩ := cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D hst.2.1
  refine ⟨((cells.finite_set_bound_12 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (is_unit_of_matrix_base_change R' ρ).2.2.1 hN, ?_⟩
  rw [(is_unit_of_matrix_base_change R' ρ).2.1]
  exact hj.map ρ

private theorem finite_compatible_decompositions (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing) : {D : FixedPairDecomposition L g | ∃ S b, C.pair_decomposition_compatible_1 S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.finset_ring_eq L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', exists_bounded_automorphy_factor_1⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => map_injective_1 (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := pair_decomposition_compatible_map cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [ring_map_comp_compatible]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := exists_bounded_automorphy_factor_1.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem finite_compatible_pair_decompositions (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (finite_valuation_data : ResidueMetricCompatibility) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : CyclicInvariantDivisor L g n} (hM : M.theta_value_entry_nonvanishing) :
    {D : CyclicInvariantDivisor L g n | ∃ S b, M.pair_decomposition_compatible_1 S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := CyclicInvariantDivisor.toFixedPairDecomposition) ((finite_compatible_decompositions cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have h_loc_1013 : M.toFixedPairDecomposition.OrderedFamilyIso D₁.toFixedPairDecomposition 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.finite_integer_condition_3 L g M.toFixedPairDecomposition 1 hM.1).1 D₁.toFixedPairDecomposition Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 h_loc_1013
    subst hΦ
    refine cyclic_divisor_ext hc (funext fun i => ?_)
    obtain ⟨-, h_mem_1423⟩ := finite_valuation_data L g M.toFixedPairDecomposition hM.1
    have hp₂ : DifferentialGenericPoint D₁.toFixedPairDecomposition (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((h_mem_1423 (M.val i) (hM.2 i)).2.2.2.2.2 D₁.toFixedPairDecomposition 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem form_weight_bound (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (finite_valuation_data : ResidueMetricCompatibility) (admissibility_condition_2 : pairing_absolute_value_hypothesis)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → sta_100 n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : Isw_100 g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : CyclicInvariantDivisor L g n} (hM : M.IsForm_1 S₀)
    (commuting_matrix_polynomial_relation : Q.finite_lattice_configuration (M.eval2_pderiv_sum_smul_map ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : CyclicInvariantDivisor L' g n} (h : (M.map ρ).pair_decomposition_compatible_1 S b D) :
    ∃ D' : CyclicInvariantDivisor L g n, (∃ S' b', M.pair_decomposition_compatible_1 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_loc_9084, -⟩ := cells.specializes_to_endomorphism_polynomial.core_identity_2 L g M.toFixedPairDecomposition hM.1.1
  have h_le_4686 : (M.map ρ).IsForm_1 S₀ :=
    ⟨⟨(h_loc_9084 L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (h_loc_9084 L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((admissibility_condition_2 L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have h_loc_17076 : D.theta_value_entry_nonvanishing := h.2.1
  have h_loc_2606 : D.card_mul_error_le = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_loc_2606 ▸ h_loc_17076.1.card, fun i hi => h_loc_17076.1.range i (h_loc_2606 ▸ hi)⟩
  have hz : (S', D.eval2_pderiv_sum_smul_map ∘ co) ∈ Q.filtered_piece_le_homogeneous_image ((M.map ρ).eval2_pderiv_sum_smul_map ∘ co) :=
    (hD.filtered_piece_le_homogeneous_image L' (M.map ρ) h_le_4686 (S', D.eval2_pderiv_sum_smul_map ∘ co)).2
      ⟨b, D, show (M.map ρ).pair_decomposition_compatible_1 (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [coordinate_factor_map] at hz
  obtain ⟨z', hz', h_loc_20426⟩ := commuting_matrix_polynomial_relation L' ρ _ hz
  obtain ⟨b', D', hme_100, co_mul_vec_eq_map_of_real_mul_vec⟩ := (hD.filtered_piece_le_homogeneous_image L M hM z').1 hz'
  refine ⟨D', ⟨_, b', hme_100⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_loc_6441, -⟩ := cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D'.toFixedPairDecomposition hme_100.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst h_loc_20426
  have h2 : D.eval2_pderiv_sum_smul_map ∘ co = ρ ∘ z'.2 := congrArg Prod.snd h_loc_20426
  refine cell_factorization_compatibility cells finite_valuation_data hg h_loc_17076 ((admissibility_condition_2 L g n D' hg hme_100.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((h_loc_6441 L' ρ).2.2.1 hme_100.1.2.1) ?_ ?_
  · show D.card_mul_error_le = D'.card_mul_error_le
    rw [h_loc_2606, ← hS', h1]
    exact hme_100.1.1.2.2.1.symm
  · refine forall_bounded_standard_monomials hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← co_mul_vec_eq_map_of_real_mul_vec] at this
    rw [coordinate_factor_map]
    exact this

theorem polynomial_valuation_criterion : abstract_statement := by
  intro finite_condition_of_radial_contraction finite_valuation_data admissibility_condition_2 g n S₀ Q co cell hg hD L _ _
  have cells := finite_condition_of_radial_contraction.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.specializes_to_endomorphism_polynomial.core_identity_2
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' h_loc_11985 co_mul_vec_eq_map_of_real_mul_vec => ?_,
    fun O D S h_loc_7349 h_loc_17076 hDN h_loc_11985 co_mul_vec_eq_map_of_real_mul_vec => ?_⟩
  · have hx := (hD.point L (M.eval2_pderiv_sum_smul_map ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.pair_decomposition_condition fun _ : Unit => (1 : L)
    rw [pair_condition_iff_exists_ne_zero hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_loc_23778 h_arg_8572
    have h_loc_576 := forall_bounded_standard_monomials (P := fun p => M.eval2_pderiv_sum_smul_map p ∈ T) hD.box.1 h_arg_8572
    have szp_100 := (cells.specializes_to_endomorphism_polynomial.generate L T g M.toFixedPairDecomposition hg h_loc_23778 hM.1.1).2 hM.1.2.2.1
      fun p hp => h_loc_576 _ (inl_mem_bounded_standard hp)
    have com_102 : ∀ i j, M.val i j ∈ T := fun i =>
      ((finite_valuation_data L g M.toFixedPairDecomposition hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T szp_100 fun j hj => h_loc_576 _ (inr_mem_bounded_standard i hj)
    obtain ⟨C₀, wed_100, is_unit_of_matrix_base_change, hN, hE⟩ :=
      (hbl L g M.toFixedPairDecomposition hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, szp_100 j w⟩, rfl⟩
    let M₀ : CyclicInvariantDivisor T g n := ⟨C₀, fun i j => ⟨M.val i j, com_102 i j⟩⟩
    have h_loc_23162 : M₀.map T.subtype = M := cyclic_divisor_ext is_unit_of_matrix_base_change rfl
    refine ⟨M₀, ⟨⟨wed_100, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, wed_100, fun i => differential_generic_point_of_map (ρ := T.subtype) Subtype.val_injective ?_⟩, h_loc_23162⟩
    · rw [← hM.1.2.2.2, ← is_unit_of_matrix_base_change]
      rfl
    · rw [is_unit_of_matrix_base_change]
      exact hM.2.2 i
  · intro commuting_matrix_polynomial_relation
    have hfin := finite_compatible_pair_decompositions cells finite_valuation_data hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, hme_100⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, hme_100.1.1.2.2.1 ▸ hme_100⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := form_weight_bound cells finite_valuation_data admissibility_condition_2 hg hD hM commuting_matrix_polynomial_relation ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact cell_factorization_compatibility cells finite_valuation_data hg hM hM' hN hN' h_loc_11985
      (forall_bounded_standard_monomials hD.box.1 fun i => congrFun co_mul_vec_eq_map_of_real_mul_vec i)
  · have h_loc_576 := forall_bounded_standard_monomials (P := fun p => D.eval2_pderiv_sum_smul_map p ∈ O) hD.box.1 co_mul_vec_eq_map_of_real_mul_vec
    have szp_100 := (cells.specializes_to_endomorphism_polynomial.generate L O.toSubring g D.toFixedPairDecomposition hg h_loc_7349 h_loc_17076.1).2 hDN
      fun p hp => h_loc_576 _ (inl_mem_bounded_standard hp)
    have com_102 : ∀ i j, D.val i j ∈ O := fun i =>
      ((finite_valuation_data L g D.toFixedPairDecomposition h_loc_17076.1).2 (D.val i) (h_loc_17076.2 i)).2.2.2.1 O.toSubring szp_100
        fun j hj => h_loc_576 _ (inr_mem_bounded_standard i hj)
    obtain ⟨D₀, wed_100, is_unit_of_matrix_base_change, hN, -⟩ :=
      (hbl L g D.toFixedPairDecomposition h_loc_17076.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, szp_100 j w⟩, rfl⟩
    let D₁ : CyclicInvariantDivisor O g n := ⟨D₀, fun i j => ⟨D.val i j, com_102 i j⟩⟩
    have h_loc_23714 : D₁.map O.subtype = D := cyclic_divisor_ext is_unit_of_matrix_base_change rfl
    have hv₁ : D₁.theta_value_entry_nonvanishing := ⟨wed_100, fun i => differential_generic_point_of_map (ρ := O.subtype) Subtype.val_injective (by rw [is_unit_of_matrix_base_change]; exact h_loc_17076.2 i)⟩
    refine ⟨D₁, hv₁, h_loc_23714, ?_⟩
    have h_loc_19143 : D₁.card_mul_error_le = cell S := by rw [← h_loc_11985, ← is_unit_of_matrix_base_change]; rfl
    show _ ↔ D₁.pair_decomposition_condition fun _ : Unit => (1 : O)
    rw [pair_condition_iff_exists_unit (hD.discr O D₁ S h_loc_7349 hv₁ (hN hDN) h_loc_19143)]
    refine exists_congr fun l => ?_
    rw [← h_loc_23714, coordinate_factor_map, Function.comp_assoc, aeval_comp_alg_hom, ValuationSubring.valuation_eq_one_iff]
    rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
