import P.ModelLiftingPrinciples_M31198
import P.LeadingCoeffMul_M54222

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance

open w_arith.PolynomialLinearAlgebra_1.Genus_1 OppositeUnipotentFactorization

variable {g : ℕ}

private theorem map_tensor_retraction {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : FixedPairDecomposition R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).exists_embedding_tensor_retraction co = ρ ∘ C.exists_embedding_tensor_retraction co :=
  rfl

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

private theorem aeval_comp_alg_hom {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem forall_bounded_standard_monomials {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = bounded_standard_monomials g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ bounded_standard_monomials g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem unit_ideal_iff_no_common_zero {R : Type} [CommRing R] {C : FixedPairDecomposition R g} {ι : Type} {δ : ι → R}
    (h : C.pair_decomposition_condition δ) : (C.pair_decomposition_condition fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem pair_condition_iff_exists_ne_zero {L : Type} [Field L] {C : FixedPairDecomposition L g} {ι : Type} {δ : ι → L}
    (h : C.pair_decomposition_condition δ) : (C.pair_decomposition_condition fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [unit_ideal_iff_no_common_zero h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem pair_condition_iff_exists_unit {O : Type} [CommRing O] [IsLocalRing O] {C : FixedPairDecomposition O g} {ι : Type}
    {δ : ι → O} (h : C.pair_decomposition_condition δ) : (C.pair_decomposition_condition fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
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

private theorem pair_decomposition_compatible_map (cells : CoreHypotheses) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : FixedPairDecomposition R g} (hs : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : FixedPairDecomposition R g} (h : C.pair_decomposition_compatible_1 S b D) : (C.map ρ).pair_decomposition_compatible_1 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, is_unit_of_matrix_base_change, -⟩ := cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D hst.2.1
  refine ⟨((cells.finite_set_bound_12 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (is_unit_of_matrix_base_change R' ρ).2.2.1 hN, ?_⟩
  rw [(is_unit_of_matrix_base_change R' ρ).2.1]
  exact hj.map ρ

private theorem finite_compatible_decompositions (cells : CoreHypotheses) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing) : {D : FixedPairDecomposition L g | ∃ S b, C.pair_decomposition_compatible_1 S b D}.Finite := by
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

private theorem form_weight_bound (cells : CoreHypotheses) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : Isw_100 g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : FixedPairDecomposition L g} (hC : C.IsForm_1 S₀) (commuting_matrix_polynomial_relation : Q.finite_lattice_configuration (C.exists_embedding_tensor_retraction co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : FixedPairDecomposition L' g} (h : (C.map ρ).pair_decomposition_compatible_1 S b D) :
    ∃ D' : FixedPairDecomposition L g, (∃ S' b', C.pair_decomposition_compatible_1 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, h_loc_9084, -⟩ := cells.specializes_to_endomorphism_polynomial.core_identity_2 L g C hC.1
  have h_le_5472 : (C.map ρ).IsForm_1 S₀ :=
    ⟨(h_loc_9084 L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (h_loc_9084 L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have h_loc_17076 : D.theta_value_entry_nonvanishing := h.1.2.1
  have h_loc_2606 : D.card_mul_error_le = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨h_loc_2606 ▸ h_loc_17076.card, fun i hi => h_loc_17076.range i (h_loc_2606 ▸ hi)⟩
  have hz : (S', D.exists_embedding_tensor_retraction co) ∈ Q.filtered_piece_le_homogeneous_image ((C.map ρ).exists_embedding_tensor_retraction co) :=
    (hD.filtered_piece_le_homogeneous_image L' (C.map ρ) h_le_5472 (S', D.exists_embedding_tensor_retraction co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [map_tensor_retraction] at hz
  obtain ⟨z', hz', h_loc_20426⟩ := commuting_matrix_polynomial_relation L' ρ _ hz
  obtain ⟨b', D', hme_100, co_mul_vec_eq_map_of_real_mul_vec⟩ := (hD.filtered_piece_le_homogeneous_image L C hC z').1 hz'
  refine ⟨D', ⟨_, b', hme_100⟩, ?_⟩
  obtain ⟨-, -, -, -, -, h_loc_6441, -⟩ := cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D' hme_100.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst h_loc_20426
  have h2 : D.exists_embedding_tensor_retraction co = ρ ∘ z'.2 := congrArg Prod.snd h_loc_20426
  refine PolynomialDegree.scaled_monomial_bound cells.specializes_to_endomorphism_polynomial.core_identity_2 cells.specializes_to_endomorphism_polynomial.relation hg h_loc_17076 (h_loc_6441 L' ρ).1 h.2.1 ((h_loc_6441 L' ρ).2.2.1 hme_100.2.1) ?_ ?_
  · rw [h_loc_2606, ← hS', h1]
    exact hme_100.1.2.2.1.symm
  · refine forall_bounded_standard_monomials hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← co_mul_vec_eq_map_of_real_mul_vec] at this
    exact this

theorem polynomial_measure_bound_4 : prime_power_bound_of_measure_uniformity := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.specializes_to_endomorphism_polynomial.core_identity_2
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' h_loc_11985 co_mul_vec_eq_map_of_real_mul_vec => ?_,
    fun O D S h_loc_7349 h_loc_17076 hDN h_loc_11985 co_mul_vec_eq_map_of_real_mul_vec => ?_⟩
  · have hx := (hD.point L (C.exists_embedding_tensor_retraction co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [pair_condition_iff_exists_ne_zero hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T h_loc_23778 h_arg_8572
    have szp_100 := (cells.specializes_to_endomorphism_polynomial.generate L T g C hg h_loc_23778 hC.1).2 hC.2.2.1
      (forall_bounded_standard_monomials hD.box.1 h_arg_8572)
    obtain ⟨C₀, wed_100, is_unit_of_matrix_base_change, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, szp_100 j w⟩, rfl⟩
    refine ⟨C₀, ⟨wed_100, hE hC.2.1, hN hC.2.2.1, ?_⟩, is_unit_of_matrix_base_change⟩
    rw [← hC.2.2.2, ← is_unit_of_matrix_base_change]
    rfl
  · intro commuting_matrix_polynomial_relation
    have hfin := finite_compatible_decompositions cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, hme_100⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, hme_100.1.2.2.1 ▸ hme_100⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := form_weight_bound cells hg hD hC commuting_matrix_polynomial_relation ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact PolynomialDegree.scaled_monomial_bound cells.specializes_to_endomorphism_polynomial.core_identity_2 cells.specializes_to_endomorphism_polynomial.relation hg hC hC' hN hN' h_loc_11985 (forall_bounded_standard_monomials hD.box.1 fun i => congrFun co_mul_vec_eq_map_of_real_mul_vec i)
  · have szp_100 := (cells.specializes_to_endomorphism_polynomial.generate L O.toSubring g D hg h_loc_7349 h_loc_17076).2 hDN (forall_bounded_standard_monomials hD.box.1 co_mul_vec_eq_map_of_real_mul_vec)
    obtain ⟨D₀, wed_100, is_unit_of_matrix_base_change, hN, -⟩ :=
      (hbl L g D h_loc_17076).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, szp_100 j w⟩, rfl⟩
    refine ⟨D₀, wed_100, is_unit_of_matrix_base_change, ?_⟩
    have h_loc_21606 : D₀.card_mul_error_le = cell S := by rw [← h_loc_11985, ← is_unit_of_matrix_base_change]; rfl
    rw [pair_condition_iff_exists_unit (hD.discr O D₀ S h_loc_7349 wed_100 (hN hDN) h_loc_21606)]
    refine exists_congr fun l => ?_
    rw [← is_unit_of_matrix_base_change, map_tensor_retraction, aeval_comp_alg_hom, ValuationSubring.valuation_eq_one_iff]
    rfl

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
