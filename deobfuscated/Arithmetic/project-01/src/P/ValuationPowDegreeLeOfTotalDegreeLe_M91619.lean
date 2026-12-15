import P.MatrixSplittingConditions_M91512

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace ProjectiveVarieties_1.F.HomogeneousPresentation
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem map_homogeneous_component_2 (φ : A →+* B) (m : ℕ) (f : is_polynomial_map N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := by
  ext α
  simp [coeff_map, coeff_homogeneousComponent, apply_ite φ]
theorem lift {φ : A →+* B} {m : ℕ} {g : is_polynomial_map N B} (h : g.IsHomogeneous m) (r : g ∈ Set.range (map φ)) : ∃ f : is_polynomial_map N A, f.IsHomogeneous m ∧ map φ f = g :=
  let ⟨f, e⟩ := r
  ⟨_, homogeneousComponent_isHomogeneous m f, by rw [map_homogeneous_component_2, e, homogeneousComponent_of_mem h, ite_eq_left rfl]⟩
theorem mem_of_homogeneous_components_mem_2 {I : Ideal (is_polynomial_map N A)} {f : is_polynomial_map N A} (h : ∀ m, homogeneousComponent m f ∈ I) : f ∈ I := f.sum_homogeneousComponent ▸ sum_mem fun m _ => h m
theorem homogeneous_ideal_map (φ : A →+* B) {I : Ideal (is_polynomial_map N A)} (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.map (map φ), ∀ m, homogeneousComponent m f ∈ I.map (map φ) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := B)
  have e : I.map (map φ) = Ideal.span {g | ∃ f ∈ I, ∃ m, map φ (homogeneousComponent m f) = g} := le_antisymm
    (Ideal.map_le_iff_le_comap.2 fun f p => mem_of_homogeneous_components_mem_2 fun m => Ideal.subset_span ⟨f, p, m, rfl⟩) (Ideal.span_le.2 (by
      rintro _ ⟨f, p, m, rfl⟩
      exact Ideal.mem_map_of_mem _ (h f p m)))
  rw [e]
  refine fun f p m => (decomposition.decompose'_apply f m) ▸ Ideal.homogeneous_span (homogeneousSubmodule (Fin N) B) _ ?_ m p
  rintro _ ⟨f, -, m, rfl⟩
  exact ⟨m, (homogeneousComponent_isHomogeneous m f).map φ⟩
theorem smooth_mollifier_commutator_deriv_bound {φ : A →+* B} (s : Function.Surjective φ) {π : A} (k : RingHom.ker φ = Ideal.span {π}) (I : Ideal (is_polynomial_map N A)) :
    (I.map (map φ)).comap (map φ) = I ⊔ Ideal.span {C π} := by
  rw [Ideal.comap_map_of_surjective _ (map_surjective φ s), ← RingHom.ker_eq_comap_bot, ker_map, k, Ideal.map_span, Set.image_singleton]
theorem local_number_field_estimate {D : Type} [CommRing D] (φ : A →+* B) (ψ : B →+* D) (I : Ideal (is_polynomial_map N A)) : (I.map (map φ)).map (map ψ) = I.map (map (ψ.comp φ)) :=
  (I.map_map _ _).trans (congrArg I.map (RingHom.ext (map_map φ ψ)))
theorem saturation_le_prime {I P : Ideal (is_polynomial_map N A)} (p : P.IsPrime) (h : I ≤ P) {l : Fin N} (n : X l ∉ P) : exists_nsmul_mem_lattice_span I ≤ P := fun _ m =>
  let ⟨e, q⟩ := m l
  (p.mem_or_mem (h q)).resolve_left fun r => n (p.mem_of_pow_mem e r)
theorem pow_mul_mem_of_span_mul_le {R : Type} [CommRing R] {J : Ideal R} {t f : R} : f ∈ J ⊔ Ideal.span {t} ↔ ∃ g, f - t * g ∈ J := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  exact exists_congr fun g => ⟨fun ⟨u, m, e⟩ => by rwa [← e, mul_comm, add_sub_cancel_left], fun m => ⟨_, m, by ring⟩⟩
theorem valuation_pow_degree_le_of_total_degree_le {R : Type} [CommRing R] {J P : Ideal R} {t x a h : R} (p : P.IsPrime) (le : J ⊔ Ideal.span {t} ≤ P) (c : ∀ f, t * f ∈ J → f ∈ J)
    (s : ∀ f ∈ P, ∃ E : ℕ, x ^ E * (a * f) ∈ J ⊔ Ideal.span {t}) (n : h ∉ P) (j : ℕ) (f w : R) (m : h * f - t ^ j * w ∈ J) : ∃ (E : ℕ) (g : R), x ^ E * a ^ j * f - t ^ j * g ∈ J := by
  induction j generalizing f w with
  | zero => exact ⟨0, f, by simp⟩
  | succ j ih =>
    obtain ⟨E, q⟩ := s f ((p.mem_or_mem (le (pow_mul_mem_of_span_mul_le.2 ⟨t ^ j * w, by rwa [← mul_assoc, ← pow_succ']⟩))).resolve_left n)
    obtain ⟨f', q⟩ := pow_mul_mem_of_span_mul_le.1 q
    obtain ⟨E', g, r⟩ := ih f' (x ^ E * a * w) (c _ (by convert sub_mem (J.mul_mem_left (x ^ E * a) m) (J.mul_mem_left h q) using 1; ring))
    exact ⟨E + E', g, by convert add_mem (J.mul_mem_left (x ^ E' * a ^ j) q) (J.mul_mem_left t r) using 1; ring⟩
theorem exists_uniform_bound_of_induction {k : Type} [Field k] {φ : A →+* k} (exists_injective_matrix_extension : Function.Surjective φ) {π : A} (ke : RingHom.ker φ = Ideal.span {π}) {J P : Ideal (is_polynomial_map N A)}
    (blo_104 : ∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J) (c : ∀ f, C π * f ∈ J → f ∈ J) (p : P.IsPrime) (hP : ∀ f ∈ P, ∀ m, homogeneousComponent m f ∈ P)
    (le : J ⊔ Ideal.span {C π} ≤ P) {l : Fin N} (n : X l ∉ P) {e e₀ : ℕ} {a : Fin N → is_polynomial_map N A}
    (ha : ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, IsSaturated_1 (J ⊔ Ideal.span {C π}) (a l * f)) (reg : ideal_generation_bound e₀ (P.map (map φ)))
    (polynomial_index_of_pair : ∀ m, ∃ j₀, ∀ (f h : is_polynomial_map N A) (j : ℕ), f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀) :
    P = exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π}) := by
  refine le_antisymm (fun f₀ m => mem_of_homogeneous_components_mem_2 (I := exists_nsmul_mem_lattice_span _) fun m₀ l₀ => ⟨e₀, by_contra fun ho => ?_⟩) (saturation_le_prime p le n)
  have coordinate_field_const : ∀ f, map φ f ∈ P.map (map φ) → f ∈ P := fun f q => ((smooth_mollifier_commutator_deriv_bound exists_injective_matrix_extension ke P).trans (sup_eq_left.2 (le_sup_right.trans le))).le q
  have ana_103 : ∀ E j : ℕ, X l ^ E * a l ^ j ∉ P := fun E j q => n ((p.mem_or_mem q).elim (p.mem_of_pow_mem E) fun r =>
    p.mem_of_pow_mem e (by simpa using add_mem (ha l).2.1 (p.mem_of_pow_mem j r)))
  have exists_alg_equiv_of_fixed_values : ∀ (j : ℕ) f, C π ^ j * f ∈ J → f ∈ J := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun f q => c f (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨j₀, hj⟩ := polynomial_index_of_pair (e₀ + m₀)
  suffices k : ∀ j : ℕ, ∃ f h w : is_polynomial_map N A, f.IsHomogeneous (e₀ + m₀) ∧ f ∉ J ⊔ Ideal.span {C π} ∧ h ∉ P ∧ h * f - C π ^ (j + 1) * w ∈ J by
    obtain ⟨f, h, w, a1, a2, a3, le_one_sub_inv_mul⟩ := k j₀
    exact (hj f h _ a1 a2 a3 (pow_mul_mem_of_span_mul_le.2 ⟨w, le_one_sub_inv_mul⟩)).not_gt j₀.lt_succ_self
  intro j
  induction j with
  | zero =>
    obtain ⟨E, q⟩ := (ha l).2.2 _ (P.mul_mem_left (X l₀ ^ e₀) (hP f₀ m m₀)) l
    obtain ⟨w, q⟩ := pow_mul_mem_of_span_mul_le.1 q
    exact ⟨_, _, w, (isHomogeneous_X_pow l₀ e₀).mul (homogeneousComponent_isHomogeneous m₀ f₀), ho, ana_103 E 1, by rwa [zero_add, pow_one, pow_one, mul_assoc]⟩
  | succ j ih =>
    obtain ⟨f, h, w, a1, a2, a3, le_one_sub_inv_mul⟩ := ih
    choose E' g' hg using fun i => valuation_pow_degree_le_of_total_degree_le p le c (fun f q => (ha i).2.2 f q i) a3 _ f w le_one_sub_inv_mul
    obtain ⟨E, hE⟩ := Finite.exists_le E'
    obtain ⟨b, hb⟩ : ∃ b : Fin N → is_polynomial_map N A, ∀ i, b i = X i ^ E * a i ^ (j + 1) := ⟨_, fun _ => rfl⟩
    have evr_100 : ∀ i, X i ^ (E + e * (j + 1)) - b i ∈ P := fun i => by
      rw [hb, pow_add, ← mul_sub, pow_mul]
      exact P.mul_mem_left _ (P.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) (ha i).2.1)
    choose g g1 g2 using fun i => show ∃ g : is_polynomial_map N A, g.IsHomogeneous (E + e * (j + 1) + (e₀ + m₀)) ∧ b i * f - C π ^ (j + 1) * g ∈ J from by
      have := blo_104 _ (J.mul_mem_left (X i ^ (E - E' i)) (hg i)) (E + e * (j + 1) + (e₀ + m₀))
      rw [mul_sub, ← mul_assoc, ← mul_assoc, pow_sub_mul_pow _ (hE i), mul_left_comm, map_sub, ← map_pow, homogeneousComponent_C_mul, map_pow,
        homogeneousComponent_of_mem (((isHomogeneous_X_pow i E).mul ((ha i).1.pow _)).mul a1), ite_eq_left rfl, ← hb] at this
      exact ⟨_, homogeneousComponent_isHomogeneous _ _, this⟩
    obtain ⟨G, extend_with_witnesses, G2⟩ := (reg _ le_self_add).2 _ (fun i => map φ (g i)) (fun i => (g1 i).map φ) fun i i' _ => ⟨0, by
      have q : b i' * g i - b i * g i' ∈ P := le (Ideal.mem_sup_left (exists_alg_equiv_of_fixed_values (j + 1) _ (by
        convert sub_mem (J.mul_mem_left (b i) (g2 i')) (J.mul_mem_left (b i') (g2 i)) using 1; ring)))
      have : X i' ^ (E + e * (j + 1)) * g i - X i ^ (E + e * (j + 1)) * g i' ∈ P := by
        convert add_mem q (sub_mem (P.mul_mem_right (g i) (evr_100 i')) (P.mul_mem_right (g i') (evr_100 i))) using 1; ring
      simpa using Ideal.mem_map_of_mem (map φ) this⟩
    obtain ⟨G, assemble_complex_blocks, rfl⟩ := lift extend_with_witnesses (map_surjective φ exists_injective_matrix_extension G)
    have q : g l - X l ^ (E + e * (j + 1)) * G ∈ P := saturation_le_prime p le_rfl n fun i => (G2 l i).imp fun r q => coordinate_field_const _ (by simpa using q)
    obtain ⟨E₁, q⟩ := (ha l).2.2 (g l - b l * G) (by convert add_mem q (P.mul_mem_right G (evr_100 l)) using 1; ring) l
    obtain ⟨w', q⟩ := pow_mul_mem_of_span_mul_le.1 q
    have hh := IsHomogeneous.sub a1 (assemble_complex_blocks.C_mul (π ^ (j + 1)))
    rw [C_pow] at hh
    refine ⟨f - C π ^ (j + 1) * G, X l ^ (E₁ + E) * a l ^ (j + 2), w', hh, fun r => a2 ?_, ana_103 (E₁ + E) (j + 2), ?_⟩
    · obtain ⟨u, r⟩ := pow_mul_mem_of_span_mul_le.1 r
      exact pow_mul_mem_of_span_mul_le.2 ⟨u + C π ^ j * G, by convert r using 1; ring⟩
    · convert add_mem (J.mul_mem_left (X l ^ E₁ * a l) (g2 l)) (J.mul_mem_left (C π ^ (j + 1)) q) using 1
      rw [hb]
      ring

variable {k : Type} [Field k] {J : Type}
theorem generated_ideal_base_change (φ : A →+* B) (G : J → is_polynomial_map N A) : gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) = (gen G).map (map φ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem polynomial_family_bound_map (φ : A →+* B) {c : ℕ} {G : J → is_polynomial_map N A} (h : polynomial_map_family_bound c G) : polynomial_map_family_bound c (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) := fun k _ ψ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k (ψ.comp φ) x ⟨o.1, fun f m => (eval₂_map φ x ψ f).symm.trans (o.2 _ ((generated_ideal_base_change φ G).ge (Ideal.mem_map_of_mem _ m)))⟩
  refine ⟨ι, κ, map φ u, fun j => (generated_ideal_base_change φ (G ∘ ι)).ge ((map_mul (map φ) u (G j)) ▸ Ideal.mem_map_of_mem _ (a j)), ?_⟩
  rwa [show row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ι κ = map φ (row_100 G ι κ) from ((RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun i j => pderiv_map.symm))).symm,
    ← map_mul, eval₂_map]
theorem tangent_map_eq_tangent_comp (φ : A →+* B) (ψ : B →+* k) (I : Ideal (is_polynomial_map N A)) {x : Fin N → k} (h : ∀ f ∈ I.map (map φ), eval₂ ψ x f = 0) :
    (∀ f ∈ I, eval₂ (ψ.comp φ) x f = 0) ∧ tangent_1 I (ψ.comp φ) x = tangent_1 (I.map (map φ)) ψ x := by
  refine ⟨fun f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), Set.ext fun w => ⟨fun t f m => ?_, fun t f m => ?_⟩⟩
  · induction m using Submodule.span_induction with
    | mem g q =>
      obtain ⟨g, q, rfl⟩ := q
      simpa only [pderiv_map, eval₂_map] using t g q
    | zero => simp
    | add a b _ _ p q => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, p, q, add_zero]
    | smul a b m q =>
      simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, h b m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, q, mul_zero]
  · simpa only [pderiv_map, eval₂_map] using t _ (Ideal.mem_map_of_mem _ m)
theorem vanishing_of_monomial_relations [IsAlgClosed k] (O : ValuationSubring k) : IsAlgClosed (IsLocalRing.ResidueField O) := IsAlgClosed.of_exists_root _ fun p local_congruence_of_intertwining ir => by
  obtain ⟨q, rfl, d, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ IsLocalRing.residue_surjective p) local_congruence_of_intertwining
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k q (d.trans_ne (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨q, m, hx⟩)
  refine ⟨IsLocalRing.residue O y, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective O k), Polynomial.coe_aeval_eq_eval] at hx
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
theorem field_range_le_of_ratios_generate [IsAlgClosed k] {I : Ideal (is_polynomial_map N k)} {k' : Type} [Field k'] {φ : k →+* k'} {x : Fin N → k'} (h : power_series_evaluation_condition I φ x) : ∃ y, power_series_evaluation_condition I (RingHom.id k) y := by
  by_contra n
  refine h.1 (funext fun l => ?_)
  have : X l ∈ I.radical := (vanishingIdeal_zeroLocus_eq_radical (K := k) I).le (mem_vanishingIdeal_iff.2 fun y m => by_contra fun q =>
    n ⟨y, fun z => q (by simp [z]), m⟩)
  obtain ⟨r, m⟩ := this
  exact eq_zero_of_pow_eq_zero (n := r) (by simpa using h.2 _ m)
theorem exists_generic_point_of_prime {P : Ideal (is_polynomial_map N k)} (p : P.IsPrime) {l : Fin N} (n : X l ∉ P) : ∃ (L : Type) (_ : Field L) (φ : k →+* L) (x : Fin N → L), power_series_evaluation_condition P φ x := by
  let ψ := (algebraMap _ (FractionRing (is_polynomial_map N k ⧸ P))).comp (Ideal.Quotient.mk P)
  have z : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => (map_eq_zero_iff _ (IsFractionRing.injective (is_polynomial_map N k ⧸ P) _)).trans Ideal.Quotient.eq_zero_iff_mem
  exact ⟨_, inferInstance, ψ.comp C, fun i => ψ (X i), fun e => n ((z _).1 (congrFun e l)), fun f m => (map_mvPolynomial_eq_eval₂ ψ f).symm.trans ((z f).2 m)⟩

theorem fixed_degree_of_valuation_conditions : ProperReductionHypotheses → exists_ideal_generation_bound_of_hom → number_field_valuation_condition_189 → FixedDegree_1 := by
  intro _ cusp_norm_bounds polynomial_index_of_pair N n K _ _ O π I exists_monic_division_degree_bound ir cont_diff_at_smul_fderiv_apply uniform_bound_self_adjoint_integral_matrix ho sj P pt
  have k := polynomial_index_of_pair N n K O π I exists_monic_division_degree_bound ir cont_diff_at_smul_fderiv_apply uniform_bound_self_adjoint_integral_matrix ho sj P pt
  obtain ⟨p, hP, le, ⟨l, hl⟩, e, a, ha⟩ := pt
  obtain ⟨e₀, reg⟩ := cusp_norm_bounds N _ _ (HomogeneousPresentation.homogeneous_ideal_map (IsLocalRing.residue O) hP)
  refine HomogeneousPresentation.exists_uniform_bound_of_induction (J := I.comap (map O.subtype)) IsLocalRing.residue_surjective (IsLocalRing.ker_residue.trans ir.maximalIdeal_eq)
    (fun f m j => Ideal.mem_comap.2 ((HomogeneousPresentation.map_homogeneous_component_2 O.subtype j f).symm ▸ ho _ m j)) (fun f m => ?_) p hP le hl ha reg k
  rw [Ideal.mem_comap, map_mul, map_C] at m
  exact (I.unit_mul_mem_iff_mem ((IsUnit.mk0 _ fun z => ir.ne_zero (Subtype.ext z)).map C)).1 m

open IsLocalRing in
theorem presentation_parameter_of_fixed_degree : ProperReductionHypotheses → number_field_valuation_condition_219 → MatrixSplittingConditions → FixedDegree_1 → prime_map_of_prime_over_alg_closed → presentation_parameter_condition := by
  intro o eta_100 sp cl pu N n K _ _ O π I exists_monic_division_degree_bound ir cont_diff_at_smul_fderiv_apply uniform_bound_self_adjoint_integral_matrix ho sj _ k _ φ
  have fb : ∀ {k₁ k₂ : Type} [Field k₁] [Field k₂] (ψ : k₁ →+* k₂) (T : Ideal (is_polynomial_map N k₁)), (T.map (map ψ)).comap (map ψ) = T ∧ exists_nsmul_mem_lattice_span (T.map (map ψ)) = (exists_nsmul_mem_lattice_span T).map (map ψ) :=
    fun {k₁ k₂} _ _ ψ T => by
      let _ := ψ.toAlgebra
      exact (o.field N k₁ k₂ T).imp_right And.left
  obtain ⟨J, blo_104⟩ : ∃ J, J = I.comap (map O.subtype) := ⟨_, rfl⟩
  have h_loc_21690 : J.map (map O.subtype) = I := blo_104 ▸ (o.closure N K K O O (RingHom.id O) I fun _ => rfl).1
  have hj : Hom J := blo_104 ▸ fun f m j => Ideal.mem_comap.2 ((map_homogeneous_component_2 O.subtype j f).symm ▸ ho _ m j)
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have sc := eta_100 N n K O π I exists_monic_division_degree_bound ir cont_diff_at_smul_fderiv_apply uniform_bound_self_adjoint_integral_matrix ho sj q G (hG.trans blo_104)
  rw [← blo_104] at sj ⊢
  by_cases i : RingHom.ker φ = ⊥
  · obtain ⟨ψ, rfl⟩ : ∃ ψ : K →+* k, ψ.comp O.subtype = φ :=
      ⟨IsFractionRing.lift ((RingHom.injective_iff_ker_eq_bot φ).2 i), RingHom.ext (IsFractionRing.lift_algebraMap ((RingHom.injective_iff_ker_eq_bot φ).2 i))⟩
    obtain ⟨P, p, h, -⟩ := cont_diff_at_smul_fderiv_apply.integral k ψ
    rw [← local_number_field_estimate, h_loc_21690]
    exact (Ideal.ext h : P = exists_nsmul_mem_lattice_span _) ▸ p
  have : IsLocalHom φ := ⟨fun a u => by_contra fun z => u.ne_zero ((eq_maximalIdeal ((RingHom.ker_isPrime φ).isMaximal i)).ge z)⟩
  obtain ⟨O', h', lo⟩ := exists_factor_valuationRing ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  obtain ⟨f, lo, hf⟩ : ∃ f : O →+* O', IsLocalHom f ∧ ∀ x, (f x : AlgebraicClosure K) = algebraMap K _ x := ⟨_, lo, fun _ => rfl⟩
  have := vanishing_of_monomial_relations O'
  rw [← ResidueField.lift_comp_residue φ, ← local_number_field_estimate, (fb _ _).2]
  refine pu N _ _ k (ResidueField.map f) _ _ ?_
  rw [← (fb _ _).2, local_number_field_estimate, ResidueField.map_comp_residue]
  obtain ⟨y, hy⟩ : ∃ y, power_series_evaluation_condition (J.map (map ((residue O').comp f))) (RingHom.id _) y := by
    obtain ⟨P, p, h, h1⟩ := cont_diff_at_smul_fderiv_apply.integral _ (algebraMap K (AlgebraicClosure K))
    obtain ⟨l, hl⟩ : ∃ l, X l ∉ P := by_contra fun z => p.ne_top ((Ideal.eq_top_iff_one P).2 ((h 1).2 fun l =>
      (z ⟨l, fun m => X_ne_zero l (h1 _ m (isHomogeneous_X _ l))⟩).elim))
    obtain ⟨L, _, ψ, x, x0, hx⟩ := exists_generic_point_of_prime p hl
    obtain ⟨k', _, φ', x', z, hz⟩ := o.proper N O' L (ψ.comp O'.subtype) x x0
    refine field_range_le_of_ratios_generate (φ := φ') ⟨z, fun g m => (Ideal.map_le_iff_le_comap (K := RingHom.ker (eval₂Hom φ' x'))).2 (fun g m => mem_of_homogeneous_components_mem_2 fun j => ?_) m⟩
    have := hz _ j ((homogeneousComponent_isHomogeneous j g).map f) (by
      have := hx (map _ (map O.subtype (homogeneousComponent j g))) ((h _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h_loc_21690.le (Ideal.mem_map_of_mem _ (hj g m j))))⟩)
      rw [eval₂_map, eval₂_map] at this
      rw [eval₂_map]
      rwa [show (ψ.comp O'.subtype).comp f = (ψ.comp (algebraMap K _)).comp O.subtype from RingHom.ext fun a => congrArg ψ (hf a)])
    rw [eval₂_map] at this
    exact (eval₂_map _ _ _ _).trans this
  have h_loc_16674 := (generated_ideal_base_change ((residue O').comp f) G).trans (congrArg _ hG)
  obtain ⟨P, pt⟩ := sp N _ _ _ _ y (h_loc_16674.symm ▸ homogeneous_ideal_map _ hj) (polynomial_family_bound_map _ sc) (h_loc_16674.symm ▸ hy)
  rw [h_loc_16674] at pt
  obtain ⟨p, hP, le, ⟨l, hl⟩, e, a, ha⟩ := pt
  suffices hle : P ≤ exists_nsmul_mem_lattice_span (J.map (map ((residue O').comp f))) from (congrArg Ideal.IsPrime (le_antisymm hle (saturation_le_prime p le hl))).mp p
  intro F m
  classical
  choose s hs using residue_surjective (R := O')
  let K' := IntermediateField.adjoin K ((fun c => (s c : AlgebraicClosure K)) '' ↑(F.coeffs ∪ Finset.univ.biUnion fun l => (a l).coeffs))
  have : FiniteDimensional K K' := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K' := NumberField.of_module_finite K K'
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K', ∀ x, x ∈ V ↔ x.1 ∈ O' := ⟨O'.comap K'.val.toRingHom, fun _ => Iff.rfl⟩
  let ι : V →+* O' := (K'.val.toRingHom.comp V.subtype).codRestrict O' fun x => (hV _).1 x.2
  let g : O →+* V := ((algebraMap K K').comp O.subtype).codRestrict V fun x => (hV _).2 ((congrArg (· ∈ O') (hf x)).mp (f x).2)
  have compatible_lift_of_unit_eval : ((residue O').comp ι).comp g = (residue O').comp f := congrArg (residue O').comp (RingHom.ext fun x => Subtype.ext (hf x).symm : ι.comp g = f)
  have un : ∀ {L : Type} [Field L] (W : ValuationSubring L) (x : W), IsUnit x ↔ x.1 ≠ 0 ∧ x.1⁻¹ ∈ W := fun W x =>
    ⟨fun u => let ⟨y, e⟩ := u.exists_right_inv; have e' : x.1 * y.1 = 1 := congrArg Subtype.val e
      ⟨left_ne_zero_of_mul_eq_one e', eq_inv_of_mul_eq_one_right e' ▸ y.2⟩, fun ⟨z, m⟩ => .of_mul_eq_one ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ z))⟩
  have : IsLocalHom ι := ⟨fun x u => (un V x).2 ⟨fun z => ((un O' _).1 u).1 (congrArg Subtype.val z), (hV _).2 ((un O' _).1 u).2⟩⟩
  have double_variable_polynomial : IsDiscreteValuationRing V := by
    rcases (o.height_one_condition_4.2 K').1 V with t | ⟨v, t⟩
    · refine (ir.not_isUnit (lo.1 π ((un O' _).2 ?_))).elim
      rw [hf]
      exact ⟨(map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z), (hV (algebraMap K K' π)⁻¹).1 (t.ge trivial)⟩
    · rw [t]
      infer_instance
  obtain ⟨ϖ, h_arg_11745⟩ := IsDiscreteValuationRing.exists_irreducible V
  have h_loc_17283 : (I.map (map (algebraMap K K'))).comap (map V.subtype) = J.map (map g) := blo_104 ▸ (o.closure N K K' O V g I fun _ => rfl).2
  have ce : ∀ u, map ((residue O').comp ι) u ∈ J.map (map ((residue O').comp f)) ↔ u ∈ J.map (map g) ⊔ Ideal.span {C ϖ} := fun u => by
    rw [← smooth_mollifier_commutator_deriv_bound residue_surjective (ker_residue.trans h_arg_11745.maximalIdeal_eq), ← compatible_lift_of_unit_eval, ← local_number_field_estimate, ← ResidueField.map_comp_residue, ← local_number_field_estimate, ← map_map, ← Ideal.mem_comap, (fb _ _).1]
    rfl
  have weierstrass_invariants_and_torsion_mem : ∀ u : is_polynomial_map N _, u.coeffs ⊆ (F.coeffs ∪ Finset.univ.biUnion fun l => (a l).coeffs) → u ∈ Set.range (map ((residue O').comp ι)) := fun u h =>
    mem_range_map_iff_coeffs_subset.2 fun c m => ⟨⟨⟨s c, IntermediateField.subset_adjoin _ _ ⟨c, h m, rfl⟩⟩, (hV _).2 (s c).2⟩, hs c⟩
  obtain ⟨F', hF⟩ := weierstrass_invariants_and_torsion_mem F Finset.subset_union_left
  choose a' a1 a2 using fun l => lift (ha l).1 (weierstrass_invariants_and_torsion_mem _ ((Finset.subset_biUnion_of_mem (fun l => (a l).coeffs) (Finset.mem_univ l)).trans Finset.subset_union_right))
  have c := cl N n K' V ϖ (I.map (map (algebraMap K K'))) double_variable_polynomial h_arg_11745 ⟨fun k _ ψ => (local_number_field_estimate _ ψ I).symm ▸ cont_diff_at_smul_fderiv_apply.integral k _, fun k _ ψ x z h =>
      (tangent_map_eq_tangent_comp _ ψ I h).2 ▸ cont_diff_at_smul_fderiv_apply.smooth k _ x z (tangent_map_eq_tangent_comp _ ψ I h).1⟩ (by rw [(fb _ _).2, uniform_bound_self_adjoint_integral_matrix]) (homogeneous_ideal_map _ ho)
    (h_loc_17283.symm ▸ fun k _ ψ x z h => (tangent_map_eq_tangent_comp g ψ J h).2 ▸ sj k _ x z (tangent_map_eq_tangent_comp g ψ J h).1) (P.comap (map ((residue O').comp ι)))
  rw [h_loc_17283] at c
  replace c := (c ⟨p.comap _, fun u m j => Ideal.mem_comap.2 ((map_homogeneous_component_2 ((residue O').comp ι) j u).symm ▸ hP _ m j), fun u m => le ((ce u).2 m), ⟨l, fun m => hl (by simpa using m)⟩, e, a',
    fun l => ⟨a1 l, Ideal.mem_comap.2 (by rw [map_sub, map_pow, map_X, a2]; exact (ha l).2.1), fun u m i => ((ha l).2.2 _ m i).imp fun r t => (ce _).1 (by
      rwa [map_mul, map_mul, map_pow, map_X, a2])⟩⟩).le (show F' ∈ _ from Ideal.mem_comap.2 (hF.symm ▸ m))
  exact fun i => (c i).imp fun r t => by simpa only [map_mul, map_pow, map_X, hF] using (ce _).2 t

end ProjectiveVarieties_1.F.HomogeneousPresentation
