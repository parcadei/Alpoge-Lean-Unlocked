import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace absolute_valuation_bound_holds

def CubicSplittingHeightData (k : Type) [Field k] (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ) : Prop :=
  ∑ i, u i = 0 ∧ (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → u i + u j ≠ 0) ∧
  (∀ π : k[X], Irreducible π → ∃ i, ¬ π ∣ u i) ∧ 0 < d ∧ (∃ i, (u i).natDegree = d) ∧
  (∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) ∧ m ≠ 0 ∧
  (∀ i (π : k[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)

theorem cubic_height_iff_data (k : Type) [Field k] :
    fourteen_le_nat_degree_add_of_seventh_pow_dvd k ↔ ∀ u m d r, CubicSplittingHeightData k u m d r → 14 ≤ m.natDegree + r := by
  constructor
  · rintro h u m d r ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩
    exact h u m d r h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102
  · intro h u m d r h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102
    exact h u m d r ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩

theorem polynomial_image_eq_sum {A B : Type} [Field A] [Field B] (φ : A →+* B) (u : Fin 4 → A[X])
    (hu : ∃ i, u i ≠ 0) (h : ∀ π : A[X], Irreducible π → ∃ i, ¬ π ∣ u i) :
    ∀ π : B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ := by
  have hI : Ideal.span (Set.range u) = ⊤ := by
    by_contra eva_108
    obtain ⟨g, hg⟩ : ∃ g, Ideal.span (Set.range u) = Ideal.span {g} :=
      ⟨Submodule.IsPrincipal.generator _,
        (Submodule.IsPrincipal.span_singleton_generator (Ideal.span (Set.range u))).symm⟩
    have hgu : ¬ IsUnit g := fun hu' => eva_108 (by rw [hg, Ideal.span_singleton_eq_top]; exact hu')
    have hdvd : ∀ i, g ∣ u i := fun i => by
      have hmem : u i ∈ Ideal.span (Set.range u) := Ideal.subset_span ⟨i, rfl⟩
      rw [hg] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    obtain ⟨i0, mul_vec_mem_kernel⟩ := hu
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact mul_vec_mem_kernel (zero_dvd_iff.mp (hdvd i0))
    obtain ⟨π, hπ, h_loc_12852⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    obtain ⟨i, hi⟩ := h π hπ
    exact hi (h_loc_12852.trans (hdvd i))
  have h_loc_6630 : (1 : A[X]) ∈ Ideal.span (Set.range u) := by
    rw [hI]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h_loc_6630
  intro π hπ
  by_contra szp_100
  push Not at szp_100
  have h1 : π ∣ (1 : B[X]) := by
    have is_unit_of_matrix_base_change := congrArg (Polynomial.map φ) hc
    rw [Polynomial.map_one, Polynomial.map_sum] at is_unit_of_matrix_base_change
    rw [← is_unit_of_matrix_base_change]
    exact Finset.dvd_sum fun i _ => by
      rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_right (szp_100 i) _
  exact hπ.not_isUnit (isUnit_of_dvd_one h1)

theorem primitive_of_map_primitive {A B : Type} [Field A] [Field B] (φ : A →+* B) (u : Fin 4 → A[X])
    (h : ∀ π : B[X], Irreducible π → ∃ i, ¬ π ∣ (u i).map φ) :
    ∀ π : A[X], Irreducible π → ∃ i, ¬ π ∣ u i := by
  intro π hπ
  by_contra szp_100
  push Not at szp_100
  have exists_weighted_homogeneous_monic_relation : 0 < (π.map φ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact hπ.natDegree_pos
  have h_loc_6260 : ¬ IsUnit (π.map φ) := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at exists_weighted_homogeneous_monic_relation
    exact lt_irrefl 0 exists_weighted_homogeneous_monic_relation
  have eva_108 : π.map φ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at exists_weighted_homogeneous_monic_relation
    exact lt_irrefl 0 exists_weighted_homogeneous_monic_relation
  obtain ⟨ρ, hρ, h_loc_11599⟩ := WfDvdMonoid.exists_irreducible_factor h_loc_6260 eva_108
  obtain ⟨i, hi⟩ := h ρ hρ
  exact hi (h_loc_11599.trans (Polynomial.map_dvd φ (szp_100 i)))

theorem irreducible_factor_multiplicity_bound {A B : Type} [Field A] [Field B] [IsAlgClosed B] (φ : A →+* B)
    (u : Fin 4 → A[X]) (m : A[X]) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) :
    ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ := by
  intro i π hπ h_loc_13844
  let : Algebra A B := φ.toAlgebra
  obtain ⟨b, hb⟩ :=
    Polynomial.exists_root_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible B hπ)
  have valuation_polynomial_data : Polynomial.aeval b (u i) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h_loc_13844 hb
  have hint : IsIntegral A b := (show IsAlgebraic A b from ⟨u i, hu i, valuation_polynomial_data⟩).isIntegral
  have hμ := h i (minpoly A b) (minpoly.irreducible hint) (minpoly.dvd A b valuation_polynomial_data)
  have h1 : π ∣ (minpoly A b).map φ := by
    have hX : Polynomial.X - Polynomial.C b ∣ (minpoly A b).map φ := by
      rw [Polynomial.dvd_iff_isRoot]
      have scaled_root_bound := minpoly.aeval A b
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at scaled_root_bound
      exact scaled_root_bound
    have h_loc_13240 : Polynomial.X - Polynomial.C b ∣ π := Polynomial.dvd_iff_isRoot.mpr hb
    exact ((Polynomial.irreducible_X_sub_C b).dvd_symm hπ h_loc_13240).trans hX
  have is_unit_of_matrix_base_change := Polynomial.map_dvd φ hμ
  rw [Polynomial.map_pow, Polynomial.map_mul] at is_unit_of_matrix_base_change
  exact (pow_dvd_pow_of_dvd h1 7).trans is_unit_of_matrix_base_change

theorem pow_dvd_of_map_pow_dvd_2 {A B : Type} [Field A] [Field B] [IsAlgClosed A] (φ : A →+* B)
    (u : Fin 4 → A[X]) (m : A[X])
    (h : ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ) :
    ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m := by
  intro i π hπ h_loc_13844
  have exists_weighted_homogeneous_monic_relation : (π.map φ).degree = 1 := by
    rw [Polynomial.degree_map]
    exact IsAlgClosed.degree_eq_one_of_irreducible A hπ
  have is_unit_of_matrix_base_change := h i _ (Polynomial.irreducible_of_degree_eq_one exists_weighted_homogeneous_monic_relation) (Polynomial.map_dvd φ h_loc_13844)
  rw [← Polynomial.map_pow, ← Polynomial.map_mul, Polynomial.map_dvd_map'] at is_unit_of_matrix_base_change
  exact is_unit_of_matrix_base_change

theorem mapped_factor_multiplicity_bound {A B : Type} [Field A] [Field B] (φ : A →+* B) {u : Fin 4 → A[X]} {m : A[X]}
    {d r : ℕ}
    (h_arg_1560 : (∀ i, u i ≠ 0) → (∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) →
      ∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ)
    (h : CubicSplittingHeightData A u m d r) : CubicSplittingHeightData B (fun i => (u i).map φ) (m.map φ) d r := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i => (Polynomial.map_ne_zero_iff hinj).mpr (h2 i), fun i j hij => ?_,
    polynomial_image_eq_sum φ u ⟨0, h2 0⟩ h4, h5, ?_, ?_, (Polynomial.map_ne_zero_iff hinj).mpr h_loc_9582, h_arg_1560 h2 h_loc_102⟩
  · rw [← Polynomial.map_sum, h1, Polynomial.map_zero]
  · rw [← Polynomial.map_add]
    exact (Polynomial.map_ne_zero_iff hinj).mpr (h3 i j hij)
  · obtain ⟨i, hi⟩ := abv_100
    exact ⟨i, by rw [Polynomial.natDegree_map]; exact hi⟩
  · intro i
    rw [Polynomial.natDegree_map]
    exact h7 i

theorem seventh_power_descent {A B : Type} [Field A] [Field B] (φ : A →+* B) {u : Fin 4 → A[X]}
    {m : A[X]} {d r : ℕ}
    (h_arg_1560 : (∀ i (π : B[X]), Irreducible π → π ∣ (u i).map φ → π ^ 7 ∣ (u i).map φ * m.map φ) →
      ∀ i (π : A[X]), Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (h : CubicSplittingHeightData B (fun i => (u i).map φ) (m.map φ) d r) : CubicSplittingHeightData A u m d r := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102⟩ := h
  have hinj := φ.injective
  refine ⟨?_, fun i h0 => h2 i ?_, fun i j hij h0 => h3 i j hij ?_, primitive_of_map_primitive φ u h4, h5, ?_,
    ?_, fun h0 => h_loc_9582 ?_, h_arg_1560 h_loc_102⟩
  · apply Polynomial.map_injective φ hinj
    rw [Polynomial.map_sum, Polynomial.map_zero]
    exact h1
  · simp only [h0, Polynomial.map_zero]
  · simp only
    rw [← Polynomial.map_add, h0, Polynomial.map_zero]
  · obtain ⟨i, hi⟩ := abv_100
    exact ⟨i, by rw [← Polynomial.natDegree_map φ]; exact hi⟩
  · intro i
    rw [← Polynomial.natDegree_map φ]
    exact h7 i
  · rw [h0, Polynomial.map_zero]

theorem exists_realization_with_prescribed_basis (F : Type) [Field F] [CharZero F] (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
    Nonempty (F →+* PadicAlgCl 2) := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ F
  obtain ⟨ι', y, hy⟩ := exists_isTranscendenceBasis' ℚ (PadicAlgCl 2)
  have hι : Cardinal.mk ι ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective hx.1.injective).trans hF
  have hK : Cardinal.continuum ≤ Cardinal.mk (PadicAlgCl 2) :=
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  have hι' : Cardinal.aleph0 < Cardinal.mk ι' := by
    by_contra hle
    push Not at hle
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis y hy
    simp only [Cardinal.lift_id] at h1
    have h2 : Cardinal.mk (PadicAlgCl 2) ≤ Cardinal.aleph0 :=
      h1.trans (max_le (max_le Cardinal.mk_le_aleph0 hle) le_rfl)
    exact absurd (hK.trans h2) (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ := (Cardinal.le_def ι ι').mp (hι.trans hι'.le)
  have hy' : AlgebraicIndependent ℚ (y ∘ e) := hy.1.comp e e.injective
  let ψ : Algebra.adjoin ℚ (Set.range x) →+* PadicAlgCl 2 :=
    (MvPolynomial.aeval (y ∘ e)).toRingHom.comp
      (hx.1.aevalEquiv.symm : Algebra.adjoin ℚ (Set.range x) →+* MvPolynomial ι ℚ)
  have hψ : Function.Injective ψ :=
    (algebraicIndependent_iff_injective_aeval.mp hy').comp hx.1.aevalEquiv.symm.injective
  let : Algebra (Algebra.adjoin ℚ (Set.range x)) (PadicAlgCl 2) := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range x)) (PadicAlgCl 2) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range x)) F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Subtype.val_injective
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) F := hx.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[Algebra.adjoin ℚ (Set.range x)] PadicAlgCl 2).toRingHom⟩

end absolute_valuation_bound_holds

theorem absolute_valuation_bound_holds : absolute_valuation_bound := by
  intro hK k _ _
  rw [absolute_valuation_bound_holds.cubic_height_iff_data] at hK ⊢
  intro u m d r h
  let Ω := AlgebraicClosure k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h_mem_2487 : absolute_valuation_bound_holds.CubicSplittingHeightData Ω (fun i => (u i).map (algebraMap k Ω))
      (m.map (algebraMap k Ω)) d r :=
    absolute_valuation_bound_holds.mapped_factor_multiplicity_bound (algebraMap k Ω) (fun h2 h_loc_102 => absolute_valuation_bound_holds.irreducible_factor_multiplicity_bound _ u m h2 h_loc_102) h
  let S : Set Ω := Set.range fun p : Option (Fin 4) × ℕ =>
    algebraMap k Ω ((p.1.elim m u).coeff p.2)
  let E := IntermediateField.adjoin ℚ S
  let F := algebraicClosure E Ω
  have : IsAlgClosed F := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have : CharZero F := ⟨fun a b hab => by
    have h' := congrArg (algebraMap F Ω) hab
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  have hS : ∀ x ∈ S, x ∈ Set.range (algebraMap F Ω) := by
    intro x hx
    have hxE : x ∈ E := IntermediateField.subset_adjoin ℚ S hx
    have hxF : x ∈ F := F.algebraMap_mem ⟨x, hxE⟩
    exact ⟨⟨x, hxF⟩, rfl⟩
  have hlift : ∀ p : k[X], (∀ n, algebraMap k Ω (p.coeff n) ∈ S) →
      ∃ q : F[X], q.map (algebraMap F Ω) = p.map (algebraMap k Ω) := by
    intro p hp
    refine (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ?_)
    rw [Polynomial.coeff_map]
    exact hS _ (hp n)
  have hw : ∀ i, ∃ q : F[X], q.map (algebraMap F Ω) = (u i).map (algebraMap k Ω) :=
    fun i => hlift _ fun n => ⟨(some i, n), rfl⟩
  choose w hw using hw
  obtain ⟨m0, hm0⟩ := hlift m fun n => ⟨(none, n), rfl⟩
  have hF : absolute_valuation_bound_holds.CubicSplittingHeightData F w m0 d r := by
    refine absolute_valuation_bound_holds.seventh_power_descent (algebraMap F Ω)
      (absolute_valuation_bound_holds.pow_dvd_of_map_pow_dvd_2 (algebraMap F Ω) w m0) ?_
    have h_loc_24996 : (fun i => (w i).map (algebraMap F Ω)) = fun i => (u i).map (algebraMap k Ω) :=
      funext hw
    rw [h_loc_24996, hm0]
    exact h_mem_2487
  have hcard : Cardinal.mk F ≤ Cardinal.aleph0 := by
    have hSc : Cardinal.mk S ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range _).to_subtype
    have hE : Cardinal.mk E ≤ Cardinal.aleph0 :=
      (IntermediateField.cardinalMk_adjoin_le ℚ S).trans
        (max_le (max_le Cardinal.mk_le_aleph0 hSc) le_rfl)
    have : Algebra.IsAlgebraic E F := algebraicClosure.isAlgebraic E Ω
    have : Module.IsTorsionFree E F :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap E F).injective
    exact (Algebra.IsAlgebraic.cardinalMk_le_max E F).trans (max_le hE le_rfl)
  obtain ⟨ψ⟩ := absolute_valuation_bound_holds.exists_realization_with_prescribed_basis F hcard
  have h_subset_84 := absolute_valuation_bound_holds.mapped_factor_multiplicity_bound ψ (fun h2 h_loc_102 => absolute_valuation_bound_holds.irreducible_factor_multiplicity_bound ψ w m0 h2 h_loc_102) hF
  have hfin := hK _ _ _ _ h_subset_84
  have e1 : m.natDegree = m0.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap k Ω) (p := m), ← hm0, Polynomial.natDegree_map]
  rw [Polynomial.natDegree_map] at hfin
  rw [e1]
  exact hfin

end w_arith.LevelSeven_1
