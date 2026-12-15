import P.RadicalModuleHypotheses_M20782

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties_1.vector_submodule_of_matrix

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (relation_monomials s N d) ℤ

def map_aeval_eq_zero_of_ker_le {A : Type} [CommRing A] (F : matrix_coordinate_polynomial s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def differential_generation_condition (s N d : ℕ) : matrix_coordinate_polynomial s N (U s N d) := sum_relation_monomials (d := d) (X : relation_monomials s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := PairedCoordinateIndices s N d ⊕ ((Fin c → PairedCoordinateIndices s N d) × (Fin c → Fin N))

def configuration_permutation_subgroup {A : Type} [CommRing A] (c d : ℕ) (F : matrix_coordinate_polynomial s N A) : J s N c d → is_polynomial_map N A :=
  Sum.elim (exists_ratio_generators d F) fun p : (Fin c → PairedCoordinateIndices s N d) × (Fin c → Fin N) => row_100 (exists_ratio_generators d F) p.1 p.2

theorem map_polynomial_of_coefficients_2 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : relation_monomials s N d → A) :
    map f (sum_relation_monomials x) = sum_relation_monomials (f ∘ x) := by
  simp only [sum_relation_monomials, map_sum, map_monomial, Function.comp]

theorem linearized_chart_variable_eq_coeff {A : Type} [CommRing A] (F : matrix_coordinate_polynomial s N A) (α : relation_monomials s N d) : map_aeval_eq_zero_of_ker_le F (X α) = F.coeff α.1 := by
  simp [map_aeval_eq_zero_of_ker_le]

theorem finite_span_of_bounded_images {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : matrix_coordinate_polynomial s N A) :
    map_aeval_eq_zero_of_ker_le (d := d) (map f F) = f.comp (map_aeval_eq_zero_of_ker_le F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [map_aeval_eq_zero_of_ker_le, coeff_map]

theorem specialize_universal_matrix (k : RadicalModuleHypotheses) {A : Type} [CommRing A] (F : matrix_coordinate_polynomial s N A) (hF : matrix_polynomial_degree_bound d F) :
    map (map_aeval_eq_zero_of_ker_le F) (differential_generation_condition s N d) = F := by
  rw [differential_generation_condition, map_polynomial_of_coefficients_2]
  have : (map_aeval_eq_zero_of_ker_le (d := d) F) ∘ (X : relation_monomials s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => linearized_chart_variable_eq_coeff F α
  rw [this]
  exact ((k.matrix_action_on_polynomial s N A F).2.2.2.1 d hF).2.2.2

theorem universal_matrix_degree_bound (k : RadicalModuleHypotheses) : matrix_polynomial_degree_bound d (differential_generation_condition s N d) :=
  ((k.matrix_action_on_polynomial s N (U s N d) 0).2.2.2.2.1 d (X : relation_monomials s N d → U s N d)).1

theorem ratio_generators_map (k : RadicalModuleHypotheses) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : matrix_coordinate_polynomial s N A)
    (β : PairedCoordinateIndices s N d) : exists_ratio_generators d (map f F) β = map f (exists_ratio_generators d F β) := by
  obtain ⟨e, -, he⟩ := (k.exists_ratio_generators s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem map_configuration_permutation (k : RadicalModuleHypotheses) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : matrix_coordinate_polynomial s N A) :
    eval_eq_zero_of_aeval_eq_zero_of_indep f (configuration_permutation_subgroup c d F) = configuration_permutation_subgroup c d (map f F) := by
  have ht : exists_ratio_generators d (map f F) = eval_eq_zero_of_aeval_eq_zero_of_indep f (exists_ratio_generators d F) := funext fun β => ratio_generators_map k f F β
  funext j
  rcases j with β | p
  · exact (ratio_generators_map k f F β).symm
  · show map f (row_100 (exists_ratio_generators d F) p.1 p.2) = row_100 (exists_ratio_generators d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (PairedCoordinateIndices s N d) (exists_ratio_generators d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem configuration_subgroup_chart (k : RadicalModuleHypotheses) {A : Type} [CommRing A] (F : matrix_coordinate_polynomial s N A) (hF : matrix_polynomial_degree_bound d F) :
    configuration_permutation_subgroup c d F = eval_eq_zero_of_aeval_eq_zero_of_indep (map_aeval_eq_zero_of_ker_le F) (configuration_permutation_subgroup c d (differential_generation_condition s N d)) := by
  rw [map_configuration_permutation k, specialize_universal_matrix k F hF]

theorem exists_specialized_minor_data (k : RadicalModuleHypotheses) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : matrix_coordinate_polynomial s N A) (x : Fin N → K) :
    power_series_evaluation_condition (gen (configuration_permutation_subgroup c d F)) φ x ↔ power_series_evaluation_condition (gen (exists_ratio_generators d F)) φ x ∧ ∀ (ι : Fin c → PairedCoordinateIndices s N d) (κ : Fin c → Fin N), eval₂ φ x (row_100 (exists_ratio_generators d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (configuration_permutation_subgroup c d F)).1 K φ x).1, ((k.gen N A (PairedCoordinateIndices s N d) (exists_ratio_generators d F)).1 K φ x).1]
  simp only [configuration_permutation_subgroup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem homogeneous_evaluation_of_generators (k : RadicalModuleHypotheses) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : matrix_coordinate_polynomial s N A) (hF : matrix_polynomial_degree_bound d F)
    (x : Fin N → K) : power_series_evaluation_condition (gen (configuration_permutation_subgroup c d (differential_generation_condition s N d))) (φ.comp (map_aeval_eq_zero_of_ker_le F)) x ↔ power_series_evaluation_condition (gen (configuration_permutation_subgroup c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (configuration_permutation_subgroup c d (differential_generation_condition s N d))).1 K (φ.comp (map_aeval_eq_zero_of_ker_le F)) x).1,
    ((k.gen N A (J s N c d) (configuration_permutation_subgroup c d F)).1 K φ x).1, configuration_subgroup_chart k F hF]
  simp only [eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map]

theorem specialize_coefficient_det_1 (k : RadicalModuleHypotheses) {A : Type} [CommRing A] (F : matrix_coordinate_polynomial s N A) (hF : matrix_polynomial_degree_bound d F)
    (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) : map_aeval_eq_zero_of_ker_le F (weighted_partial_coeff_matrix I (differential_generation_condition s N d)).det = (weighted_partial_coeff_matrix I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.matrix_action_on_polynomial s N (U s N d) (differential_generation_condition s N d)).2.2.2.2.2.1 A (map_aeval_eq_zero_of_ker_le F)).2.2.1 I, specialize_universal_matrix k F hF]

theorem eval_rename_subtype {A : Type} [CommRing A] (F : matrix_coordinate_polynomial s N A) (w : U s N d) :
    coefficient_eval_hom F (rename Subtype.val w) = map_aeval_eq_zero_of_ker_le F w := by
  simp only [coefficient_eval_hom, map_aeval_eq_zero_of_ker_le, coe_eval₂Hom, eval₂_rename]
  rfl

def valuative_approximation (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : is_polynomial_map N (U s N d)) * X l ^ e ∈ gen (configuration_permutation_subgroup c d (differential_generation_condition s N d))}

theorem mem_valuative_approximation_iff {u : U s N d} : u ∈ valuative_approximation s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : is_polynomial_map N (U s N d)) * X l ^ e ∈ gen (configuration_permutation_subgroup c d (differential_generation_condition s N d)) := Iff.rfl

def RootCorootAxioms (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (weighted_partial_coeff_matrix I (differential_generation_condition s N d)).det = u}

theorem exists_universal_minor_det {u : U s N d} : u ∈ RootCorootAxioms s N d ↔ ∃ I, (weighted_partial_coeff_matrix I (differential_generation_condition s N d)).det = u := Iff.rfl

theorem exists_finset_span_eq (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem exists_independent_subfamily_span_eq {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev WeightedSequenceRelations (Adj_100 WeightedColumnData : Finset (U s N d)) : Type := {x // x ∈ Adj_100} × {x // x ∈ WeightedColumnData}

def weighted_norm_bound (s N : ℕ) (f : matrix_coordinate_polynomial s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : matrix_coordinate_polynomial s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem weighted_norm_bound.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem weighted_norm_bound.add {f g : matrix_coordinate_polynomial s N ℂ → (Fin N → ℂ) → ℂ} (hf : weighted_norm_bound s N f) (hg : weighted_norm_bound s N g) :
    weighted_norm_bound s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (weighted_norm_bound.mono hR hC le_rfl (Nat.le_add_right _ _)) (weighted_norm_bound.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem weighted_norm_bound.mul {f g : matrix_coordinate_polynomial s N ℂ → (Fin N → ℂ) → ℂ} (hf : weighted_norm_bound s N f) (hg : weighted_norm_bound s N g) :
    weighted_norm_bound s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem weighted_norm_bound.const (a : ℂ) : weighted_norm_bound s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem weighted_norm_bound.coeff (α : RelationTerm s N →₀ ℕ) : weighted_norm_bound s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem weighted_norm_bound.exists_complex_lattice_realization (i : Fin N) : weighted_norm_bound s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem weighted_norm_bound.spec (w : U s N d) : weighted_norm_bound s N fun F _ => map_aeval_eq_zero_of_ker_le F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [map_aeval_eq_zero_of_ker_le] using weighted_norm_bound.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, linearized_chart_variable_eq_coeff] using hp.mul (weighted_norm_bound.coeff α.1)

theorem weighted_norm_bound.ev (q : is_polynomial_map N (U s N d)) : weighted_norm_bound s N fun F x => eval x (map (vector_submodule_of_matrix.map_aeval_eq_zero_of_ker_le F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using weighted_norm_bound.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (weighted_norm_bound.exists_complex_lattice_realization i)

theorem weighted_norm_bound.eventually_norm_sub_fderiv_le_second_variable {ι : Type} [Fintype ι] (f : ι → matrix_coordinate_polynomial s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, weighted_norm_bound s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (weighted_norm_bound.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end ProjectiveVarieties_1.vector_submodule_of_matrix

namespace ProjectiveVarieties_1

open vector_submodule_of_matrix

theorem valuation_of_radical_module : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation := by
  intro k s N c d
  obtain ⟨Adj_100, h_le_4924, h_arg_19⟩ := exists_finset_span_eq (valuative_approximation s N c d)
  obtain ⟨WeightedColumnData, hle_123, h_arg_14503⟩ := exists_finset_span_eq (RootCorootAxioms s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L), matrix_polynomial_degree_bound d F →
      (iterated_derivative_bound c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : WeightedSequenceRelations Adj_100 WeightedColumnData, O.valuation (map_aeval_eq_zero_of_ker_le F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : matrix_polynomial_degree_bound d F₀ := by
        have := hF
        rwa [matrix_polynomial_degree_bound, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (configuration_permutation_subgroup c d (differential_generation_condition s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.exists_ratio_generators s N d).2 (U s N d) (differential_generation_condition s N d) (universal_matrix_degree_bound k)).1 β
        · exact (k.gen N (U s N d) (PairedCoordinateIndices s N d) (exists_ratio_generators d (differential_generation_condition s N d))).2.2.1 d c
            ((k.exists_ratio_generators s N d).2 (U s N d) (differential_generation_condition s N d) (universal_matrix_degree_bound k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.common_zero_eq_zero N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (configuration_permutation_subgroup c d (differential_generation_condition s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (map_aeval_eq_zero_of_ker_le F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (exists_specialized_minor_data k _ F₀ x).1 ((homogeneous_evaluation_of_generators k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, eva_108⟩ := hR K _ x hx'.1
          exact eva_108 (hx'.2 ι κ))
      obtain ⟨ta, global_bound_of_local_estimates, h_ne_zero_172⟩ := exists_independent_subfamily_span_eq ((IsLocalRing.residue O).comp (map_aeval_eq_zero_of_ker_le F₀)) h_arg_19
        (mem_valuative_approximation_iff.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, denominator_mul_height_le_prod, htb'⟩ := exists_independent_subfamily_span_eq ((IsLocalRing.residue O).comp (map_aeval_eq_zero_of_ker_le F₀)) h_arg_14503 (exists_universal_minor_det.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, specialize_coefficient_det_1 k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, global_bound_of_local_estimates⟩, ⟨tb, denominator_mul_height_le_prod⟩), ?_⟩
      show O.valuation (map_aeval_eq_zero_of_ker_le (map O.subtype F₀) (ta * tb)) = 1
      rw [finite_span_of_bounded_images, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (map_aeval_eq_zero_of_ker_le F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h_ne_zero_172).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, global_bound_of_local_estimates⟩, ⟨tb, denominator_mul_height_le_prod⟩⟩, wed_100⟩
      have hv' : O.valuation (map_aeval_eq_zero_of_ker_le F (ta * tb)) = 1 := wed_100
      obtain ⟨-, m, hm⟩ := mem_valuative_approximation_iff.1 (h_le_4924 global_bound_of_local_estimates)
      obtain ⟨I, rfl⟩ := exists_universal_minor_det.1 (hle_123 denominator_mul_height_le_prod)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : matrix_coordinate_polynomial s N O, map O.subtype F₀ = F ∧ matrix_polynomial_degree_bound d F₀ :=
        ⟨sum_relation_monomials (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [map_polynomial_of_coefficients_2]
          exact ((k.matrix_action_on_polynomial s N L F).2.2.2.1 d hF).2.2.2, ((k.matrix_action_on_polynomial s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [finite_span_of_bounded_images, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (map_aeval_eq_zero_of_ker_le F₀ (ta * (weighted_partial_coeff_matrix I (differential_generation_condition s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold iterated_derivative_bound polynomial_map_family_condition
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have h_mem_1067 := (homogeneous_evaluation_of_generators k φ F₀ h₀ x).2 ((exists_specialized_minor_data k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := h_mem_1067.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← specialize_coefficient_det_1 k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : WeightedSequenceRelations Adj_100 WeightedColumnData) (F : matrix_coordinate_polynomial s N ℂ) (R : ℝ), matrix_polynomial_degree_bound d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ con_100 (exists_ratio_generators d F), ‖x‖ = 1 → ∃ (ι : Fin c → PairedCoordinateIndices s N d) (κ : Fin c → Fin N),
        ‖map_aeval_eq_zero_of_ker_le F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (row_100 (exists_ratio_generators d F) ι κ)‖ := by
    have h_lt_1192 : ∀ p : WeightedSequenceRelations Adj_100 WeightedColumnData, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : is_polynomial_map N (U s N d)) * X l ^ m ∈ gen (configuration_permutation_subgroup c d (differential_generation_condition s N d)) := fun p => mem_valuative_approximation_iff.1 (h_le_4924 p.1.2)
    choose eva_108 m hm using h_lt_1192
    choose q hq using fun (p : WeightedSequenceRelations Adj_100 WeightedColumnData) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := weighted_norm_bound.eventually_norm_sub_fderiv_le_second_variable (ι := WeightedSequenceRelations Adj_100 WeightedColumnData × Fin N × J s N c d)
      (fun t F x => eval x (map (map_aeval_eq_zero_of_ker_le F) (q t.1 t.2.1 t.2.2))) fun t => weighted_norm_bound.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := weighted_norm_bound.eventually_norm_sub_fderiv_le_second_variable (ι := WeightedSequenceRelations Adj_100 WeightedColumnData) (fun p F _ => map_aeval_eq_zero_of_ker_le F p.2.1) fun p => weighted_norm_bound.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have hlo_118 : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : map_aeval_eq_zero_of_ker_le F p.1.1 * x i ^ m p = ∑ j, eval x (map (map_aeval_eq_zero_of_ker_le F) (q p i j)) * eval x (configuration_permutation_subgroup c d F j) := by
      have := congrArg (fun w => eval x (map (map_aeval_eq_zero_of_ker_le F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, configuration_subgroup_chart k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → PairedCoordinateIndices s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact eva_108 p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → PairedCoordinateIndices s N d) × (Fin c → Fin N) => ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (configuration_permutation_subgroup c d F j)‖ ≤ ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (configuration_permutation_subgroup c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖map_aeval_eq_zero_of_ker_le F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖ := by
        calc ‖map_aeval_eq_zero_of_ker_le F p.1.1‖ ≤ ‖map_aeval_eq_zero_of_ker_le F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (map_aeval_eq_zero_of_ker_le F) (q p i j)) * eval x (configuration_permutation_subgroup c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (map_aeval_eq_zero_of_ker_le F) (q p i j))‖ * ‖eval x (configuration_permutation_subgroup c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg hlo_118 _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖map_aeval_eq_zero_of_ker_le F p.1.1‖ * ‖map_aeval_eq_zero_of_ker_le F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg hlo_118 _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (row_100 (exists_ratio_generators d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlo_118 _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (WeightedSequenceRelations Adj_100 WeightedColumnData),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [eval_rename_subtype]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [eval_rename_subtype] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end ProjectiveVarieties_1
