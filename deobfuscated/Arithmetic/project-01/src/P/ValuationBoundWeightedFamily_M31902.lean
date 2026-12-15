import P.IntegralValuationPresentation_M93984
import P.ExistsPrimeLeOfDerivativeDetNotMem_M90541
import P.IsIntegralOfPrimeLocalTests_M26928
import P.PrimeSpecializationOfUniformizer_M26507
import P.ExistsExponentialCountingParameters_M85387
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.B
open MvPolynomial SmoothHypersurfaces_1 Set IntermediateField
namespace curve_critical_locus_bound

theorem valuation_bound_weighted_family {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → is_polynomial_map N A) (P) : coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) P = f (coefficient_eval G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [coefficient_eval, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map] : coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) = f.comp (coefficient_eval G)) P

variable (o : ArithmeticAtlasHypotheses) {N n d p : ℕ} {K E Ω R R₀ R' J ι : Type} [Field K] [Field E] [Field Ω] [Field R] [Field R₀] [Field R'] [Fintype J]
include o
theorem up {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {G : J → is_polynomial_map N A} (h : polynomial_family_bounds n d 0 0 G) : polynomial_family_bounds n d 0 0 (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) :=
  ((o.gen N A J G).2.2.2 B ψ).2.2.2 n d 0 0 h

theorem differential_dependence_of_paired_bounds [CharZero K] [Algebra K Ω] [Algebra K R] [Algebra Ω R'] {j : R →+* R'} (euler_derivation_extension : compatible_field_maps (algebraMap K Ω) j) (f : UniformBounds_1.extension_valuation_condition Ω R')
    (h : GT.GeneralType_1 K R) : GT.GeneralType_1 Ω R' := by
  let _ := ((algebraMap Ω R').comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω R' := .of_algebraMap_eq fun _ => rfl
  exact o.sub K Ω R' R ⟨j, euler_derivation_extension.1⟩ h f ⟨fun a => isAlgebraic_algebraMap (⟨a, euler_derivation_extension.2.1.ge mem_top⟩ : adjoin Ω (range j))⟩

theorem uniform_bound_of_projective_generators_1 (sp : Spec) [CharZero E] [IsAlgClosed E] [Algebra E Ω] [Algebra E R₀] [Algebra Ω R'] {j : R₀ →+* R'} (fg : UniformBounds_1.extension_valuation_condition E R₀)
    (euler_derivation_extension : compatible_field_maps (algebraMap E Ω) j) {G : J → is_polynomial_map N Ω} (pro_100 : polynomial_family_bounds n d 0 0 G) {x : Fin N → R'} {l : Fin N} (xl : x l = 1)
    (top : adjoin Ω (range x) = ⊤) (on : ∀ i, aeval x (G i) = 0) : ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (G₀ : J → is_polynomial_map N B),
      T ⊆ B → eval_eq_zero_of_aeval_eq_zero_of_indep (B.val : B →+* Ω) G₀ = G → ∀ σ : B →ₐ[E] E, ∃ x' : Fin N → R₀,
        polynomial_family_bounds n d 0 0 (eval_eq_zero_of_aeval_eq_zero_of_indep (σ : B →+* E) G₀) ∧ polynomial_family_condition_at (eval_eq_zero_of_aeval_eq_zero_of_indep (σ : B →+* E) G₀) x' := by
  obtain ⟨T₁, f1, h1⟩ := sp E Ω R₀ R' j fg euler_derivation_extension (Fin N) Unit x (fun _ => univ) fun _ => image_univ.symm ▸ top
  obtain ⟨T₂, f2, h2⟩ := o.finite_field_of_ideal_conditions N n d 0 0 Ω J G pro_100
  refine ⟨T₁ ∪ T₂, f1.union f2, ?_⟩
  rintro B G₀ h rfl σ
  obtain ⟨x', a, b⟩ := h1 B σ (subset_union_left.trans h)
  have e : x' l = 1 := by
    have := b (X l - 1) (by rw [eval₂_sub, eval₂_X, eval₂_one, xl, sub_self])
    rwa [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
  refine ⟨x', up o _ (h2 B _ G₀ Subtype.val_injective (fun z m => ⟨⟨z, h (.inr m)⟩, rfl⟩) rfl),
    ((o.gen N E J _).1 R₀ _ x').1.2 ⟨Function.ne_iff.2 ⟨l, e.trans_ne one_ne_zero⟩, fun i => (eval₂_map (σ : B →+* E) x' _ (G₀ i)).trans
      (b _ ((eval₂_map (B.val : B →+* Ω) x _ (G₀ i)).symm.trans (on i)))⟩,
    top_unique ((a ()).ge.trans (adjoin.mono _ _ _ ?_))⟩
  rintro _ ⟨i, -, rfl⟩
  exact ⟨i, l, by rw [e, div_one]⟩

theorem prime_specialization_of_uniformizer (eval_product_coeff_relation : homogeneous_valuation_tests_nonempty) (sp : Spec) (bounded_complexity_of_uniform_implication : field_extension_and_tuple_algebraicity) (derivative_transformed_section : homogeneous_test_restricted_valuation_condition) (ci : derivation_sum_mem_valuation_subring) (pu : valuation_descent) (gc : valuation_cover_by_derivation_stable_algebras) (subgroup_image_eq_orbit : valuation_representation_condition)
    [CharZero K] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra K R] [Algebra Ω R'] [Finite ι] [inst : Algebra ℚ Ω]
    (ld : ∀ (O : ValuationSubring Ω) (y : Ω), Over ℚ O → ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → Ω), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation ℚ Ω Ω, D y / y = ∑ i, c i * (D (algebraMap K Ω (z i)) / algebraMap K Ω (z i)))
    {y : ι → K} {G : J → is_polynomial_map N K} {x : Fin N → R} {j : R →+* R'} (top : adjoin ℚ (range y) = ⊤) (pro_100 : polynomial_family_bounds n d 0 0 G) (pt : polynomial_family_condition_at G x)
    (tr : Algebra.trdeg K R = n) (g : GT.GeneralType_1 K R) (euler_derivation_extension : compatible_field_maps (algebraMap K Ω) j) {τ : Fin p → K} (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (transfer_definable_iff_from_distinguished_model : field_tuple_condition_2 n R' (algebraMap K Ω ∘ τ)) (le : field_extension_parameter_condition n p Ω R') :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → Ω), π ≠ 0 ∧ ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) →
      log_derivation_matrix_integrality ℚ O {z | (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) (O.comap (algebraMap K Ω)) G →
        (O.comap (algebraMap K Ω)).valuation z = 1} τ π := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨E, τ', _, hE, tb, h_loc_8968⟩ := vanishing_of_monomial_relations (τ := algebraMap K Ω ∘ τ) (ind.map' (f := IsScalarTower.toAlgHom ℚ K Ω) (algebraMap K Ω).injective)
  obtain ⟨l₀, n0⟩ := Function.ne_iff.1 pt.1.1
  have t1 := adjoin_image_eq_top_of_base_change euler_derivation_extension.1 euler_derivation_extension.2.1 (special_linear_polynomial_differential_condition.isi_100 n0 pt.2)
  have exists_transformed_matrix_data := euler_derivation_extension.2.2.trans tr
  obtain ⟨R₀, _, _, j₀, fg, h_arg_3167, -, g₀⟩ := derivative_transformed_section n p E Ω R' τ' exists_transformed_matrix_data (h_loc_8968.symm ▸ transfer_definable_iff_from_distinguished_model)
  obtain ⟨T₁, f1, h1⟩ := uniform_bound_of_projective_generators_1 o sp fg h_arg_3167 (up o (algebraMap K Ω) pro_100) (l := l₀) ((congrArg j (inv_mul_cancel₀ n0)).trans (map_one j)) t1
    fun i => by
      have := congrArg j ((special_linear_polynomial_differential_condition.scalar_of_preserves_annihilator (pro_100.1 i) (x l₀)⁻¹ x).trans (mul_eq_zero_of_right _ (show aeval x (G i) = 0 from pt.1.2 (G i) (Ideal.subset_span ⟨i, rfl⟩))))
      rw [map_zero, aeval_def, eval₂_comp_left, show j.comp (algebraMap K R) = (algebraMap Ω R').comp (algebraMap K Ω) from
        RingHom.ext euler_derivation_extension.1] at this
      exact (eval₂_map (algebraMap K Ω) _ (algebraMap Ω R') (G i)).trans this
  obtain ⟨e⟩ := eval_product_coeff_relation N (N - (n + 1)) d J
  obtain ⟨C, definable_polynomial_system, c1, c2⟩ := exists_least_finite_coeff_set G
  obtain ⟨T, hT⟩ : ∃ T : Fin e.t → Set K, ∀ l, T l = {coefficient_eval G (e.φ l), (coefficient_eval G (e.φ l))⁻¹} ∪ (range y ∪ C) := ⟨_, fun _ => rfl⟩
  have rational_box_approximation_of_coordinates : ∀ l, (T l).Finite := fun l => by
    rw [hT]
    exact (toFinite _).union ((finite_range y).union definable_polynomial_system)
  have aeval_sum_eq_zero_iff : ∀ l, adjoin ℚ (T l) = ⊤ := fun l => top_unique (top.ge.trans (adjoin.mono _ _ _ fun z m => (hT l).ge (.inr (.inl m))))
  obtain ⟨B, spec_sup_to_inverse, hB, ⟨σ₀⟩⟩ := ring E (f1.union ((definable_polynomial_system.union (finite_iUnion rational_box_approximation_of_coordinates)).image (algebraMap K Ω)))
  choose G₀ hG using fun i => exists_prime_le_of_derivative_det_not_mem (B.val : B →+* Ω) (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K Ω) G i)
    fun α => ⟨⟨_, hB (.inr ⟨_, .inl (c1 i α), rfl⟩)⟩, (coeff_map (algebraMap K Ω) (G i) α).symm⟩
  replace hG : eval_eq_zero_of_aeval_eq_zero_of_indep (B.val : B →+* Ω) G₀ = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K Ω) G := _root_.funext hG
  obtain ⟨s, hs⟩ : ∃ s : ∀ l, T l → B, ∀ l c, (s l c : Ω) = algebraMap K Ω c :=
    ⟨fun l c => ⟨_, hB (.inr ⟨c, .inr (mem_iUnion.2 ⟨l, c.2⟩), rfl⟩)⟩, fun _ _ => rfl⟩
  choose q P A z D hA local_orbit_comparison using fun l => gc ℚ K (T l) (rational_box_approximation_of_coordinates l) (aeval_sum_eq_zero_iff l)
  choose D' hD using fun l ν b => ((o.smooth_hypersurface_condition_1 ℚ Ω).2.2 K).1 (D l ν b)
  choose r φ hφ using fun l ν =>
    haveI := exists_valuation_extension_adjoin (aeval_sum_eq_zero_iff l) (hA l ν).2.1
    haveI := (rational_box_approximation_of_coordinates l).to_subtype
    pu K Ω p τ E ((congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))) ind hE (Fin (P l)) (A l ν) (z l ν) (D l ν) (D' l ν) B (T l) (s l) (hA l ν).1 spec_sup_to_inverse
      (hA l ν).2.2.1 (fun b => ((hA l ν).2.2.2 b).2.2) (hD l ν) fun c => ⟨c, (hA l ν).2.1 c.2, (hs l c).symm⟩
  choose x' hx using h1 B G₀ (subset_union_left.trans hB) hG
  obtain ⟨σ, hσ⟩ : ∃ σ : Option (Σ l ν, Fin (r l ν)) → B →ₐ[E] E, ∀ l ν h, σ (some ⟨l, ν, h⟩) = φ l ν h :=
    ⟨fun a => a.elim σ₀ fun u => φ u.1 u.2.1 u.2.2, fun _ _ _ => rfl⟩
  obtain ⟨m, π, h_loc_21154, core⟩ := ci N n d p E Ω R₀ J _ τ' (fun h => eval_eq_zero_of_aeval_eq_zero_of_indep (σ h : B →+* E) G₀) (fun h => x' (σ h)) p0 (exists_finite_transcendence_basis_subfamily _ _ tb)
    (h_arg_3167.2.2.symm.trans exists_transformed_matrix_data) (g₀ (differential_dependence_of_paired_bounds o euler_derivation_extension ((congrArg IntermediateField.FG t1).mp (fg_adjoin_of_finite (finite_range _))) g)) ((bounded_complexity_of_uniform_implication E Ω R₀ R' j₀ fg h_arg_3167 n p).1.2 le)
    fun h => hx (σ h)
  have e1 : ∀ a, algebraMap E Ω (τ' a) = algebraMap K Ω (τ a) := congrFun h_loc_8968
  have e2 : ∀ i, algebraMap E Ω (tendsto_of_flat_valuation_transfer τ' i) = algebraMap K Ω (tendsto_of_flat_valuation_transfer τ i) := fun i => by
    rw [← IntermediateValuations.valuation_extension_algebra_map, ← IntermediateValuations.valuation_extension_algebra_map]
    exact congrArg (tendsto_of_flat_valuation_transfer · i) h_loc_8968
  simp only [e1, e2] at core
  have exists_invariant_of_bounded_degree : ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) → Over ℚ O := fun O h a => by
    rw [IsScalarTower.algebraMap_apply ℚ K Ω]
    exact h a
  refine ⟨m, π, h_loc_21154, fun O hO => ?_⟩
  by_cases h : (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) (O.comap (algebraMap K Ω)) G
  · obtain ⟨shifted_commutator_sandwich_eq_zero, l, mul_106⟩ := (e.good K _ G pro_100.1).1 h.2
    obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := ValuedPolynomialMaps.valuation_eq_one_iff_mem_and_inv.1 mul_106
    obtain ⟨ν, hν⟩ := local_orbit_comparison l _ hO ((hT l).le.trans (union_subset (pair_subset ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq) (union_subset (range_subset_iff.2 h.1) (c2 _ shifted_commutator_sandwich_eq_zero))))
    obtain ⟨-, -, a1, a2⟩ := hA l ν
    refine subgroup_image_eq_orbit K Ω p m _ O _ τ π _ _ ind a1 (fun i => ⟨fun _ => ValuedPolynomialMaps.valuation_eq_one_iff_mem_and_inv.2 ⟨a1.tb.1.ne_zero i, hν (a2 i).1, hν (a2 i).2.1⟩, hν (a2 i).1⟩)
      fun i I => hφ l ν _ (fun O₂ u evr_100 blm_100 => ?_) O (image_subset_iff.2 hν)
    have cf : ∀ i α, ∃ c, algebraMap E Ω ((eval_eq_zero_of_aeval_eq_zero_of_indep (φ l ν u : B →+* E) G₀ i).coeff α) = (φ l ν u (s l c) : Ω) := fun i α =>
      ⟨⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩, congrArg Subtype.val ((coeff_map (φ l ν u : B →+* E) (G₀ i) α).trans (congrArg (φ l ν u) (Subtype.ext
        ((((coeff_map (B.val : B →+* Ω) (G₀ i) α).symm.trans (congrArg (fun H : J → is_polynomial_map N Ω => (H i).coeff α) hG)).trans
          (coeff_map (algebraMap K Ω) (G i) α)).trans (hs l ⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩).symm))))⟩
    have := (core O₂ (exists_invariant_of_bounded_degree O₂ fun a => evr_100 ⟨_, (A l ν).algebraMap_mem a, rfl⟩)).2 (some ⟨l, ν, u⟩) (fun t => D' l ν (I t))
    rw [hσ] at this
    simp only [hD] at this
    refine this ((e.good Ω O₂ (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap E Ω) (eval_eq_zero_of_aeval_eq_zero_of_indep (φ l ν u : B →+* E) G₀)) fun i => ((hx _).1.1 i).map _).2 ⟨fun i α => (cf i α).elim fun c w => ?_, l, ?_⟩)
      (fun t i α => (cf i α).elim fun c w => by rw [w]; exact (blm_100 c).2 (I t)) i
    · exact mem_of_eq_of_mem ((coeff_map (algebraMap E Ω) _ α).trans w) (show _ ∈ (O₂ : Set Ω) from (blm_100 c).1)
    obtain ⟨c, c', d1, d2⟩ : ∃ c c' : T l, c.1 = coefficient_eval G (e.φ l) ∧ c'.1 = (coefficient_eval G (e.φ l))⁻¹ :=
      ⟨⟨_, (hT l).ge (.inl (.inl rfl))⟩, ⟨_, (hT l).ge (.inl (.inr rfl))⟩, rfl, rfl⟩
    have tez_100 : coefficient_eval G₀ (e.φ l) = s l c := Subtype.ext (by
      rw [hs, d1, ← valuation_bound_weighted_family, ← hG, valuation_bound_weighted_family]
      rfl)
    have twm_100 : s l c * s l c' = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, hs, hs, d1, d2, ← map_mul, mul_inv_cancel₀ mul_106, map_one]
      rfl)
    have analytic_tensor_entry : (φ l ν u (s l c) : Ω) * φ l ν u (s l c') = 1 :=
      congrArg Subtype.val ((map_mul (φ l ν u) _ _).symm.trans ((congrArg (φ l ν u) twm_100).trans (map_one (φ l ν u))))
    rw [valuation_bound_weighted_family, valuation_bound_weighted_family, tez_100]
    exact ValuedPolynomialMaps.valuation_eq_one_iff_mem_and_inv.2 ⟨left_ne_zero_of_mul_eq_one analytic_tensor_entry, (blm_100 c).1,
      mem_of_eq_of_mem (inv_eq_of_mul_eq_one_right analytic_tensor_entry) (show _ ∈ (O₂ : Set Ω) from (blm_100 c').1)⟩
  · obtain ⟨⟨v, M, M', v1, v2, v3⟩, -⟩ := core O (exists_invariant_of_bounded_degree O hO)
    choose q' z c c1 curve_point_vanishing_of_fiber_hypotheses using fun b => ld O (v b) (exists_invariant_of_bounded_degree O hO)
    refine ValuationExtension_5.valuation_multilinear_expansion (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun u => absurd u h⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (curve_point_vanishing_of_fiber_hypotheses b D)).trans (IntermediateValuations.sum_fiber_eq_sum_sigma c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O.zero_mem
end curve_critical_locus_bound

theorem finite_valuation_of_descent : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → Spec → field_extension_and_tuple_algebraicity → homogeneous_test_restricted_valuation_condition → polynomial_coordinate_height_comparison → derivation_sum_mem_valuation_subring → valuation_descent → valuation_cover_by_derivation_stable_algebras → valuation_representation_condition → valuation_unit_test_condition := by
  intro o eval_product_coeff_relation sp bounded_complexity_of_uniform_implication derivative_transformed_section local_congruence_of_intertwining ci pu gc subgroup_image_eq_orbit N n d K R R' J ι _ _ _ _ _ _ _ _ y G x j top pro_100 pt tr ge g euler_derivation_extension
  obtain ⟨p, τ, ind, transfer_definable_iff_from_distinguished_model, le⟩ := local_congruence_of_intertwining n K R R' j (special_linear_polynomial_differential_condition.fg_of_adjoin_ratios_eq_top pt.2) ge tr euler_derivation_extension
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), transfer_definable_iff_from_distinguished_model, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : tendsto_of_flat_valuation_transfer τ i = 1 := Fin.cases (motive := fun i => tendsto_of_flat_valuation_transfer τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold sum_bilinear_columns_mul_transpose
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  obtain ⟨m, π, h_loc_21154, h⟩ := curve_critical_locus_bound.prime_specialization_of_uniformizer o eval_product_coeff_relation sp bounded_complexity_of_uniform_implication derivative_transformed_section ci pu gc subgroup_image_eq_orbit (inst := AlgebraicClosure.instAlgebra K) (o.hypersurface_valuation_condition_2 ℚ K)
    top pro_100 pt tr g euler_derivation_extension p0 ind transfer_definable_iff_from_distinguished_model le
  obtain ⟨r, f, pair_eq_code_of_equality, hn⟩ := o.valuation_field_of_reduction ℚ K p m τ π h_loc_21154
  refine ⟨p, r, τ, f, ind, pair_eq_code_of_equality, transfer_definable_iff_from_distinguished_model, fun O exists_invariant_of_bounded_degree => hn O _ ?_⟩
  rintro O' rfl
  exact h O' exists_invariant_of_bounded_degree

end ProjectiveVarieties_1.B
