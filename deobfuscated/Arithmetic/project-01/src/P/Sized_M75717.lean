module
public import P.JacobianSystem_M69832
public import P.RingHomIntConstantEq_M41209

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

variable {g M : ℕ}

def weighted_relation_ideal (P : WeightedGenerators g M) (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.sta_100 k) :=
  P.valuation_approximation_of_dedekind.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

def frame_monomial_indices (P : WeightedGenerators g M) (f : Frame g M) : Finset P.sta_100 :=
  (Finset.univ.image fun i => (Sum.inl (f i) : P.sta_100))ᶜ

structure WeightedFramePolynomials (P : WeightedGenerators g M) where
  c : ℕ
  constant_coeff_pos_of_quadratic : 0 < c
  W : Frame g M → MvPolynomial P.sta_100 ℤ
  weighted_homogeneous_2 : ∀ f, (W f).IsWeightedHomogeneous P.weighted_norm_mul_le (matrix_size_bound_3 g)
  aeval_eq_smul : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f)
  D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ
  weighted_homogeneous_1 : ∀ E, (D E).IsWeightedHomogeneous P.weighted_norm_mul_le (g + 2)
  aeval_eq_scalar_mul : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E)
  r : ℕ
  ch : Fin r → MvPolynomial P.sta_100 ℤ
  weighted_homogeneous : ∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g)
  exists_integer_weights : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
    aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n)
  ch_aeval_ne_zero : ∀ k, aeval P.standard_monomial (ch k) ≠ 0
  inv_sqrt_one_add_sq_mem : ∀ σ, derivation_index_compatibility σ → (rank_reindex_matrix M σ).1 ≠ 0 → ∃ k,
    aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1
  k₁ : Fin r
  k₂ : Fin r
  a : ℤ
  a_ne_zero : a ≠ 0
  m : ℕ
  exists_chart_for_parameter_fiber : Fin m → Fin r × Frame g M × (Fin g → Der_100 g M)
  eqn : ∀ α, frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 → MvPolynomial P.sta_100 ℤ
  Δ : Fin m → MvPolynomial P.sta_100 ℤ
  section_mem_ring_of_prime_power_window : ∀ α i, eqn α i ∈ P.valuation_approximation_of_dedekind
  polynomial_family_spec : ∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.weighted_norm_mul_le e
  mul_right_compatibility : ∀ α, (Matrix.of fun i j : frame_monomial_indices P (exists_chart_for_parameter_fiber α).2.1 =>
    pderiv (j : P.sta_100) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ P.valuation_approximation_of_dedekind, Δ α * G ∈ Ideal.span (Set.range (eqn α))
  chart_coordinates_avoid_ideal : ∀ α, W (exists_chart_for_parameter_fiber α).2.1 ∉ P.valuation_approximation_of_dedekind ∧ D (exists_chart_for_parameter_fiber α).2.2 ∉ P.valuation_approximation_of_dedekind ∧
    C a * (ch (exists_chart_for_parameter_fiber α).1 * D (exists_chart_for_parameter_fiber α).2.2 * W (exists_chart_for_parameter_fiber α).2.1) ∣ Δ α
  weighted_product_mem_radical : ∀ k f E, C a * (ch k * D E * W f) ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range Δ)).radical
  etale : ∀ k f E, (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient
      (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f i)))) :
    MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C a * (ch k * D E * W f)))).toRingHom.Etale
  N₁ : ℕ
  initial_bound_pos : 0 < N₁
  mem_radical_span_of_basic_open_cover : ∀ k, C (N₁ : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range W)).radical ∧
    C (N₁ : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range D)).radical
  Nf : ℕ
  final_bound_pos : 0 < Nf
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ Nf →
    ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
    ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (weighted_relation_ideal P k ω).IsPrime ∧
      (∀ k', ch k' ∉ P.valuation_approximation_of_dedekind → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ weighted_relation_ideal P k ω) ∧
      (∀ f, W f ∉ P.valuation_approximation_of_dedekind → MvPolynomial.map (Int.castRingHom k) (W f) ∉ weighted_relation_ideal P k ω) ∧
      (∀ E, D E ∉ P.valuation_approximation_of_dedekind → MvPolynomial.map (Int.castRingHom k) (D E) ∉ weighted_relation_ideal P k ω) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial P.sta_100 k ⧸ weighted_relation_ideal P k ω)
        [Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
          Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]

structure WeightedFramePolynomials.Sized_1 {P : WeightedGenerators g M} (d : WeightedFramePolynomials P) (S : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ S
  sized : weighted_tuple_condition_1 S (Sum.elim (fun l => period_fraction_map g (P.standard_monomial l)) (period_scalar_of_rank_data_1 M))
  weight : ∀ y, P.wt y ≤ S
  deg_101 : d.c ≤ S ∧ d.r ≤ S ∧ (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ S ∧ d.m ≤ S ∧
    d.a.natAbs * d.N₁ * d.Nf ∣ S.factorial
  filtered_piece_le_homogeneous_image : (∀ f, Bounded_1 S (d.W f)) ∧ (∀ E, Bounded_1 S (d.D E)) ∧ (∀ k, Bounded_1 S (d.ch k)) ∧
    Bounded_1 S (X (Sum.inr P.root) : MvPolynomial P.sta_100 ℤ)
  exists_curve_derivation_bound : ∃ f : Fin S → MvPolynomial P.sta_100 ℤ,
    (∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 S (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.weighted_norm_mul_le e) ∧
    (∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, S.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧ height_polynomial_bound S q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, d.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial P.sta_100 ℤ),
      (∃ a, n ∣ S.factorial ^ a) ∧ d.Δ α = n • Δ ∧ Bounded_1 S Δ ∧
      (Matrix.of fun i j : frame_monomial_indices P (d.exists_chart_for_parameter_fiber α).2.1 => pderiv (j : P.sta_100) (d.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (d.eqn α))

private theorem ring_hom_int_constant_eq {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem constant_mul_mem_of_dvd {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem quotient_mem_radical_span {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem span_localization_eq_top_of_mem_radical {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem exists_generator_image_ne_zero {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem etale_localization_evaluation {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := CoordinateRings.vanishes_of_vanishes_on_cover (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ring_hom_int_constant_eq _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem weighted_frame_polynomial_representation (P : WeightedGenerators g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    {Ψ : Type} (U : Ψ → P.exists_factor_cyclic_quotient) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (U l))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (fr l i)))) :
        MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {extended_automorphy_subgroup : MvPolynomial P.sta_100 ℤ} (h_loc_2815 : extended_automorphy_subgroup ∉ P.valuation_approximation_of_dedekind)
    (ht : Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))]
    (f : Frame g M) (hf : W f ∉ P.valuation_approximation_of_dedekind) {arithmetic_matrix_subgroup : MvPolynomial P.sta_100 ℤ} (h_loc_17460 : arithmetic_matrix_subgroup ∉ P.valuation_approximation_of_dedekind)
    (hfu : (aeval fun i : polynomial_grid g => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind arithmetic_matrix_subgroup))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f i)))) :
        MvPolynomial (polynomial_grid g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind arithmetic_matrix_subgroup)).toRingHom.Etale) :
    Nonempty (valuation_level_condition.ScaledCoordinateDerivations ℤ
      (fun s => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
        (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f s)))))
      (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (W f)))) := by
  classical
  have pairing_sub_left : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) := inferInstance
  let ι : P.exists_factor_cyclic_quotient →+* relative_polynomial g := Ideal.Quotient.lift P.valuation_approximation_of_dedekind (aeval P.standard_monomial).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.valuation_approximation_of_dedekind G) = aeval P.standard_monomial G := fun G => rfl
  have h_inj_60 : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have eva_108 : ∀ G, G ∉ P.valuation_approximation_of_dedekind → aeval P.standard_monomial G ≠ 0 := fun G hG h => hG ((P.mem_ideal_iff_aeval_eq_zero G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) := (eva_108 extended_automorphy_subgroup h_loc_2815).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g)
      (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [h_inj_60 (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : polynomial_grid g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (relative_polynomial g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((relative_derivation a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
  have hd : ∀ a r, d a (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) r) =
      relative_derivation a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have dif_105 : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
        (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (f' j)))))).det =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f') := by
    intro f'
    rw [show frame_index M f' = combine_polynomial_indices fun s => theta_constant M (f' s) from rfl, ← combine_indices_algebra_map]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have hlo_136 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
        (algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
          (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl a))))) = ⊤ := by
    have h := CoordinateRings.localized_evaluation_map (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup) U ht
      (fun l i => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have h_loc_9054 : algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup))
      (Ideal.Quotient.mk P.valuation_approximation_of_dedekind arithmetic_matrix_subgroup) ≠ 0 := fun h => eva_108 arithmetic_matrix_subgroup h_loc_17460 (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f) ≠ 0 := fun h =>
    eva_108 _ hf (by rw [hW, h, mul_zero])
  refine w_arith.AnalyticHypotheses.matrix_specialization_of_injective_map hinj _
    (fun f' => algebraMap P.exists_factor_cyclic_quotient (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind extended_automorphy_subgroup)) (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (W f'))) d (c : relative_polynomial g) (fun f' => ?_) hlo_136
    (fun ω hω => @CoordinateRings.smooth_localization_relation ℤ _ (relative_polynomial g) (polynomial_grid g) _ _ _ _ _ _ _ _
      pairing_sub_left _ _ hinj _ _ h_loc_9054 (etale_localization_evaluation _ _ _ hfu) d
      (by have h := dif_105 f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, dif_105]

private theorem cyclotomic_aeval_residue_character (hM : 0 < M) :
    Polynomial.aeval (residue_character_component M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : residue_character_component M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [residue_character_component, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem WeightedFramePolynomials.exists_bounded_framed_cone {P : WeightedGenerators g M} (d : WeightedFramePolynomials P) {S : ℕ} (hd : d.Sized_1 S)
    (hlo_168 : polynomial_level_condition g M) : ∃ T : FramedConeData g M, FramedConeSizeBound T S := by
  classical
  obtain ⟨-, hM, -, hfin, trace_bound_of_entry_bounds, -, -, h_loc_1568, -⟩ := hlo_168
  have eva_108 : ∀ G, G ∉ P.valuation_approximation_of_dedekind ↔ aeval P.standard_monomial G ≠ 0 := fun G => (P.mem_ideal_iff_aeval_eq_zero G).not
  obtain ⟨value, h_loc_302⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, Siegel_1 τ →
      ∀ (G : MvPolynomial P.sta_100 ℤ) (F : polynomial_index_space_1 g), aeval P.standard_monomial G = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F →
        ∀ x : complex_coordinate_domain g, x.1 none = 1 → matrix_of_coordinates x.1 = τ →
          aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : Siegel_1 τ then (P.cone_condition_of_prime_windows h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.cone_condition_of_prime_windows hτ).choose_spec⟩
  have h_lt_913 : 0 < d.a.natAbs * d.N₁ * d.Nf :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 d.a_ne_zero) d.initial_bound_pos) d.final_bound_pos
  have haN : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → d.a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right d.a.natAbs d.N₁).mul_right d.Nf).trans h))
  have h_loc_11732 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → (d.N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left d.N₁ d.a.natAbs).mul_right d.Nf).trans h)
  have h_loc_15928 : d.Nf ∣ d.a.natAbs * d.N₁ * d.Nf := dvd_mul_left _ _
  have h_loc_8913 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (d.W f))).radical := fun N hN k =>
    quotient_mem_radical_span _ _ (constant_mul_mem_of_dvd (h_loc_11732 N hN) (d.mem_radical_span_of_basic_open_cover k).1)
  have h_loc_5576 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (d.D E))).radical := fun N hN k =>
    quotient_mem_radical_span _ _ (constant_mul_mem_of_dvd (h_loc_11732 N hN) (d.mem_radical_span_of_basic_open_cover k).2)
  have h_loc_2870 : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k, Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → Der_100 g M) =>
        Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C d.a * (d.ch k * d.D p.2 * d.W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C d.a * d.ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have h_loc_3918 : C (N : ℤ) * d.ch k = C b * (C d.a * d.ch k) := by rw [hb, C_mul]; ring
      rw [h_loc_3918, map_mul (Ideal.Quotient.mk P.valuation_approximation_of_dedekind) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C d.a * d.ch k)))
    have hmem : Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C d.a * d.ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (d.W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (d.D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, h_loc_8913 N hN k⟩, h_loc_5576 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨binary_component, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, d.a.natAbs * d.N₁ * d.Nf ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k))) :=
    fun N hN k => CoordinateRings.smooth_localization_away _ _ (h_loc_2870 N hN k) fun p =>
      CoordinateRings.smooth_of_etale_aeval _ (d.etale k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.sta_100 ℤ) ∈ P.valuation_approximation_of_dedekind := by
    intro y
    obtain ⟨q, hq, tan_101⟩ := P.integral y
    refine ⟨q, hq, (P.mem_ideal_iff_aeval_eq_zero _).2 ?_⟩
    have hφ : (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M) :=
      MvPolynomial.ringHom_ext (fun n => ring_hom_int_constant_eq _ _ n)
        (fun a => by simp [WeightedGenerators.standard_monomial])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans tan_101
  refine ⟨{
      cone :=
        { θ := Der_100 g M, η := P.η, Φ := Frame g M, A := Fin d.m, wt := P.wt, «I» := P.valuation_approximation_of_dedekind,
          eventually_filtration_succ_eq := fun G hG n => P.weighted_homogeneous_component_mem hG n, integral := hint,
          k₁ := matrix_size_bound_3 g, W := d.W, weighted_homogeneous_2 := d.weighted_homogeneous_2,
          bound := fun α => frame_monomial_indices P (d.exists_chart_for_parameter_fiber α).2.1,
          eqn := d.eqn, section_mem_ring_of_prime_power_window := d.section_mem_ring_of_prime_power_window, Δ := d.Δ, polynomial_family_spec := d.polynomial_family_spec,
          mul_right_compatibility := d.mul_right_compatibility, span := d.span }
      index_equiv_3 := Equiv.refl _, frame_equiv := Equiv.refl _, value := value, c := d.c, constant_coeff_pos_of_quadratic := d.constant_coeff_pos_of_quadratic, k₁_eq := rfl,
      dense_rational_place_criterion := ?_, ρ := (aeval P.standard_monomial : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] relative_polynomial g).toRingHom,
      evaluation_identity_1 := rfl, map_X_inl := fun a => aeval_X _ _, map_cone_weight := d.aeval_eq_smul, D := d.D, weighted_homogeneous_1 := d.weighted_homogeneous_1,
      map_matrix_element := d.aeval_eq_scalar_mul, root := X (Sum.inr P.root), root_weighted_homogeneous := ?_,
      map_root_1 := (aeval_X _ _).trans P.general_position_singleton_of_pow_eq_one,
      r := d.r, ch := d.ch, weighted_homogeneous := d.weighted_homogeneous, exists_integer_weights := ?_,
      polynomial_ne_zero_1 := fun k => (eva_108 _).2 (d.ch_aeval_ne_zero k),
      exists_polynomial_of_mem := fun F hF => P.exists_substitution_difference hF, exists_mul_pow_mem_of_mem_minimal_prime := ?_,
      polynomial_degree_condition_124 := fun G d hG => P.relative_degree_of_weighted_homogeneous hG,
      N₀ := d.a.natAbs * d.N₁ * d.Nf, initial_index_pos := h_lt_913, smooth := hsmooth,
      matrix_of_diagonal_off_range := fun N hN k => span_localization_eq_top_of_mem_radical _ (h_loc_8913 N hN k),
      span_range_deriv_eq_top_of_transcendence_basis := fun N hN k => span_localization_eq_top_of_mem_radical _ (h_loc_5576 N hN k), univariate_coordinate_grading := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, monic_1 := Polynomial.cyclotomic.monic _ _,
      prime_condition_4 := ?_, separable_mod_prime := fun p hp h_loc_6042 => (d.fibre p hp fun h => h_loc_6042 (h.trans h_loc_15928)).1,
      k₁ := d.k₁, k₂ := d.k₂, fibre := ?_, exists_product_dvd_delta := ?_, mem_radical_span_of_basic_open_cover := ?_ },
    hd.level, ?_, hd.weight,
    ⟨hd.deg_101.1, hd.deg_101.2.1, hd.deg_101.2.2.1, (Fintype.card_fin d.m).trans_le hd.deg_101.2.2.2.1,
      hd.deg_101.2.2.2.2⟩, hd.filtered_piece_le_homogeneous_image, hd.exists_curve_derivation_bound⟩
  · intro τ hτ
    obtain ⟨x₀, h_arg_10531, h_arg_9899⟩ := exists_siegel_lift_with_value hτ 1
    have wed_100 : ∀ (G : MvPolynomial P.sta_100 ℤ) (F : polynomial_index_space_1 g),
        aeval P.standard_monomial G = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F →
        aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ F :=
      fun G F h => h_loc_302 τ hτ G F h x₀ h_arg_9899 h_arg_10531
    have blo_104 : ∀ f, w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (frame_index M f) = derivation_divergence M τ f := fun f => by
      change (frame_index M f).1 x₀ = _
      rw [frame_index_apply, h_arg_9899, h_arg_10531, one_pow, one_mul]
    have hT : ∀ σ, w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_reindex_matrix M σ).1 = theta_level_value M τ σ := by
      intro σ
      rw [rank_reindex_matrix, SubmonoidClass.coe_finsetProd, map_prod, theta_level_value]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (theta_constant M (σ s)).1 x₀ = _
      rw [theta_coordinate_apply, h_arg_9899, h_arg_10531, one_mul]
    have h_loc_3366 : ∀ f, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (d.W f) =
        d.c * derivation_divergence M τ f := fun f => by
      rw [wed_100 (d.W f) ((d.c : polynomial_index_space_1 g) * frame_index M f) (by rw [map_mul, map_natCast]; exact d.aeval_eq_smul f),
        map_mul, map_natCast, blo_104]
    have h_loc_17076 : ∀ E, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (d.D E) =
        d.c * w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_index_polynomial M E) := fun E => by
      rw [wed_100 (d.D E) ((d.c : polynomial_index_space_1 g) * rank_index_polynomial M E) (by rw [map_mul, map_natCast]; exact d.aeval_eq_scalar_mul E),
        map_mul, map_natCast]
    have hI : ∀ G ∈ P.valuation_approximation_of_dedekind, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = 0 := fun G hG =>
      (wed_100 G 0 (by rw [map_zero]; exact (P.mem_ideal_iff_aeval_eq_zero G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := h_loc_1568.2 τ hτ
    let φ : rational_polynomial_subalgebra g M →+* ℂ :=
      (w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀).toRingHom.comp (rational_polynomial_subalgebra g M).val.toRingHom
    have h_ne_zero_604 : φ (rank_reindex_matrix M σ) ≠ 0 := by
      change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_reindex_matrix M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := exists_generator_image_ne_zero φ _ (h_loc_1568.1 σ hσ).1 h_ne_zero_604
    obtain ⟨E, hE⟩ := exists_generator_image_ne_zero φ _ (h_loc_1568.1 σ hσ).2 h_ne_zero_604
    change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (frame_index M f) ≠ 0 at hf
    change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x₀ (rank_index_polynomial M E) ≠ 0 at hE
    rw [blo_104] at hf
    have hc' : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.constant_coeff_pos_of_quadratic.ne'
    change (∀ G ∈ P.valuation_approximation_of_dedekind, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (d.Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (d.W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (d.W f) = d.c * derivation_divergence M τ f
    refine ⟨hI, ?_, ⟨f, by rw [h_loc_3366]; exact mul_ne_zero hc' hf⟩, h_loc_3366⟩
    obtain ⟨h_loc_22116, h_loc_7430⟩ := d.inv_sqrt_one_add_sq_mem σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra szp_100
    push Not at szp_100
    let ψ : MvPolynomial P.sta_100 ℤ →+* ℂ :=
      (aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range d.Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact szp_100 α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (d.weighted_product_mem_radical h_loc_22116 f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (theta_value_at_level M τ) fun y => value y τ) (C d.a * (d.ch h_loc_22116 * d.D E * d.W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, wed_100 _ _ h_loc_7430, hT, h_loc_17076, h_loc_3366] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using d.a_ne_zero
  · rw [← P.root_weight_eq_zero]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.sta_100)
  · intro k
    obtain ⟨n, hn, e⟩ := d.exists_integer_weights k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [polynomial_index_of_multiplicities, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := d.exists_integer_weights k
    obtain ⟨hx, hxi⟩ := P.standard_evaluation_integral G
    obtain ⟨m', hm'⟩ := integral_element_multiple_mem hfin trace_bound_of_entry_bounds h_loc_1568 hn hx hxi
    obtain ⟨F, hF, h_monic_44⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.standard_monomial G * aeval P.standard_monomial (d.ch k) ^ m' = _
    rw [e, ← h_monic_44]
    rfl
  · intro N hN k f hf
    change d.W f ∉ P.valuation_approximation_of_dedekind at hf
    by_cases ht : C (N : ℤ) * d.ch k ∈ P.valuation_approximation_of_dedekind
    · have h0 : (0 : P.exists_factor_cyclic_quotient) ∈ Submonoid.powers (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C (N : ℤ) * d.ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have h_loc_20200 : aeval P.standard_monomial (d.ch k) ≠ 0 := fun h =>
        ht ((P.mem_ideal_iff_aeval_eq_zero _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, d.D E ∉ P.valuation_approximation_of_dedekind := by
        by_contra szp_100
        push Not at szp_100
        obtain ⟨n, hn⟩ := h_loc_5576 N hN k
        have h_loc_22273 : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.valuation_approximation_of_dedekind (d.D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (szp_100 E))
        rw [h_loc_22273, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_ideal_iff_aeval_eq_zero, map_pow] at hn
        exact ht ((P.mem_ideal_iff_aeval_eq_zero _).2 (pow_eq_zero_iff'.1 hn).1)
      have h_loc_17460 : C d.a * (d.ch k * d.D E * d.W f) ∉ P.valuation_approximation_of_dedekind := by
        rw [eva_108, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero h_loc_20200 ((eva_108 _).1 hE)) ((eva_108 _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (relative_polynomial g) := charZero_of_injective_algebraMap (algebraMap ℚ (relative_polynomial g)).injective
        exact_mod_cast d.a_ne_zero
      have := hsmooth N hN k
      exact weighted_frame_polynomial_representation P d.W d.aeval_eq_smul
        (fun p : Frame g M × (Fin g → Der_100 g M) =>
          Ideal.Quotient.mk P.valuation_approximation_of_dedekind (C d.a * (d.ch k * d.D p.2 * d.W p.1)))
        Prod.fst (fun p => d.etale k p.1 p.2) ht (h_loc_2870 N hN k) f hf h_loc_17460 (d.etale k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.sta_100 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.valuation_approximation_of_dedekind
    rw [P.mem_ideal_iff_aeval_eq_zero, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.general_position_singleton_of_pow_eq_one, Polynomial.aeval_algebraMap_apply, cyclotomic_aeval_residue_character hM, map_zero]
  · intro p hp h_loc_6042 transfer_of_algebraic_independent_images _ _ ω hω
    exact (d.fibre p hp fun h => h_loc_6042 (h.trans h_loc_15928)).2 transfer_of_algebraic_independent_images ω hω
  · intro α
    exact ⟨(d.exists_chart_for_parameter_fiber α).1, (d.exists_chart_for_parameter_fiber α).2.1, (d.exists_chart_for_parameter_fiber α).2.2, (d.chart_coordinates_avoid_ideal α).1, (d.chart_coordinates_avoid_ideal α).2.1,
      (dvd_mul_left _ _).trans (d.chart_coordinates_avoid_ideal α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN _ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (d.weighted_product_mem_radical k f E)
    convert h using 1
    rw [hb, C_mul]
    ring
  · refine (congrArg (weighted_tuple_condition_1 S) (funext fun x => ?_)).mpr hd.sized
    rcases x with l | c
    · exact congrArg (period_fraction_map g) (aeval_X P.standard_monomial l)
    · rfl

end w_arith.AbelianHeights_1.PolynomialRelations_11
