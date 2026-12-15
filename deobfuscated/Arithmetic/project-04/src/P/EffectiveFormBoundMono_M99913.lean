module
public import P.CosetUniformErrorBound_M37426
public import P.FormalRelationOfSectionGerm_M32959

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module MvPolynomial w_arith.V.EffectiveForm_1 ProperIntegralSchemeData

private theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {g g' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : Exceptional_1 g t) : Exceptional_1 g' t := by
  obtain ⟨H, hH, hb, he⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

private theorem quot_of_size_mono {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : g ≤ g') (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, he⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, he⟩

private theorem pair_bound_mono {g g' : ℕ} {P : AbcStatement_1.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono_1 h (hP.2.2.1 b),
    fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

private theorem differential_form_bound_mono {k : Type} [Field k] [NumberField k] {V : ProperIntegralSchemeData k}
    {D : V.X.IdealSheafData} {g g' : ℕ} {d : V.PrimitiveElementDerivationData D} {T : Fin V.dim → Fin (V.M + 1)}
    {N : ℕ} {ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]} (h : g ≤ g') (hs : differential_form_condition_2 g d T ω) :
    differential_form_condition_2 g' d T ω := by
  obtain ⟨h₁, h₂, ⟨t, ht, u, hu, hD⟩, h₄⟩ := hs
  refine ⟨pair_bound_mono h h₁, h₂.trans h,
    ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hD⟩, fun i => ?_⟩
  obtain ⟨f, hf, he⟩ := h₄ i
  exact ⟨f, quot_of_size_mono h hf, he⟩

private theorem finite_bounded_int_mv_polynomials (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite := by
  classical
  let f : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ :=
    fun H m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  refine Set.Finite.of_finite_image (f := f)
    ((Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    rw [Set.mem_univ_pi]
    intro m
    set c := H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc : c.natAbs ≤ 2 ^ e := by
      by_cases hm : (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hH.2
      · simp [c, MvPolynomial.notMem_support_iff.mp hm]
    have habs : |c| ≤ 2 ^ e := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
    exact Set.mem_Icc.2 (abs_le.1 habs)
  · intro H₁ h₁ H₂ h₂ heq
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun heq fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      simpa [f] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have hlt : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → H.coeff m = 0 := fun H hH =>
        coeff_eq_zero_of_totalDegree_lt (hH.1.trans_lt (hi.trans_le
          (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 (by omega)))))
      rw [hlt _ h₁, hlt _ h₂]

private theorem aeval_ne_zero_of_independent_vars {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  intro h
  have is_unit_of_matrix_base_change : H.map (algebraMap ℤ ℚ) = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [aeval_map_algebraMap]; exact h)
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [is_unit_of_matrix_base_change]; simp))

private theorem map_polynomial_substitution {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : σ → A) (H : MvPolynomial σ ℤ) : f (aeval x H) = aeval (fun i => f (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem paired_coordinate_eq_ratio {k : Type} [Field k] [NumberField k]
    {V : ProperIntegralSchemeData k} {D : V.X.IdealSheafData} (d : V.PrimitiveElementDerivationData D)
    (T : Fin V.dim → Fin (V.M + 1)) :
    (d.unit_torsion_decomposition.x ∘ fun l => paired_coordinate_index (T l)) = fun l => V.coord (T l) / V.coord 0 := by
  funext l
  have h₁ : (⟨2 * (T l : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = T l :=
    Fin.ext (by change 2 * (T l : ℕ) / 2 = _; omega)
  have h₂ : 2 * (T l : ℕ) % 2 = 0 := by omega
  simp only [Function.comp, PrimitiveElementDerivationData.unit_torsion_decomposition, exists_homogeneous_tensor_poly, integral_parameter_coordinate, paired_coordinate_index, h₂, pow_zero, mul_one]
  rw [h₁]

theorem arithmetic_geometry_bound : arithmetic_geometry_condition_16 := by
  classical
  intro hS G hG k _ _ V D hD a N ω hω r ε hε
  obtain ⟨g₀, d, T, h_arg_14586⟩ := hS k V D hD (N + 1) ω
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  set g := g₀ + a + n with hg
  have log_height_le_of_size_bound : differential_form_condition_2 g d T ω := differential_form_bound_mono (by omega) h_arg_14586
  set E : ℕ := ∑ j ∈ Finset.range (r + 1), G (g + j) with hE
  have hGE : ∀ j ≤ r, G (g + j) ≤ E := fun j hj =>
    Finset.single_le_sum (f := fun j => G (g + j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hind : AlgebraicIndependent ℚ fun l => V.coord (T l) / V.coord 0 := by
    rw [← paired_coordinate_eq_ratio d T]
    exact log_height_le_of_size_bound.1.2.1
  set S := (finite_bounded_int_mv_polynomials E (Fin V.dim)).toFinset.filter (· ≠ 0) with h_loc_17124
  set Φ : V.K := ∏ H ∈ S, aeval (fun l => V.coord (T l) / V.coord 0) H with h_arg_2180
  have hΦ : Φ ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    aeval_ne_zero_of_independent_vars hind (Finset.mem_filter.1 hH).2
  set A : Set V.K := insert Φ⁻¹ (Set.range fun i => V.coord i / V.coord 0) with h_arg_14139
  have h_loc_3887 : (Algebra.adjoin ℚ A).FG :=
    ⟨insert Φ⁻¹ (Finset.univ.image fun i => V.coord i / V.coord 0), by simp [h_arg_14139]⟩
  obtain ⟨Z, int_109, hreg⟩ := number_field_extension_property_2 k V _ h_loc_3887
  refine ⟨Z, E, int_109, ?_⟩
  intro F _ _ _ hr P h_loc_3635 h_loc_22298 y z hy hz
  have h_le_1793 : ∀ f ∈ A, formal_series_relation P.pt f := fun f hf => hreg P.pt h_loc_3635 f (Algebra.subset_adjoin hf)
  choose s hs using fun i => h_le_1793 _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := h_le_1793 Φ⁻¹ (Set.mem_insert _ _)
  obtain ⟨w, c, hw, hc, ⟨j, hj⟩, hyc⟩ := id hy
  have inj := IsFractionRing.injective (V.X.presheaf.stalk P.pt) V.K
  have hc₀ : algebraMap _ V.K (c 0) ≠ 0 := fun h => V.diagonal_generator_ne_zero_1 0 (by rw [hc 0, h, zero_smul])
  have hcs : ∀ i, c i = s i * c 0 := fun i => inj (by
    rw [map_mul, hs i]
    change _ = V.coord i / V.coord 0 * _
    rw [hc i, hc 0, smul_eq_mul, smul_eq_mul]
    field_simp)
  have h_mem_1062 : IsUnit (c 0) := isUnit_of_mul_isUnit_right (hcs j ▸ hj)
  set ψ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
    with h_loc_18013
  have h_loc_25110 : ∀ i, y i = ψ (c i) := fun i => hyc i
  have hy₀ : y 0 ≠ 0 := by
    rw [h_loc_25110 0]
    exact (map_ne_zero P.iso).2 (h_mem_1062.map (V.X.residue P.pt).hom).ne_zero
  have uniform_points_of_torsion_orbit_sum : ∀ i, ψ (s i) = y i / y 0 := fun i => by
    rw [eq_div_iff hy₀, h_loc_25110 i, h_loc_25110 0, hcs i, map_mul]
  have hr₀ : 0 < finrank k F := Module.finrank_pos
  rcases hG g k V D d T a N ω hD hω (by omega) ⟨log_height_le_of_size_bound.1, log_height_le_of_size_bound.2.1, log_height_le_of_size_bound.2.2.2⟩ F P h_loc_22298 y z hy hz hy₀
    with hex | hle
  · exfalso
    obtain ⟨H, h_loc_107, h_loc_24104, h_loc_9833⟩ := hex
    have h_mem_412 : H ∈ S := Finset.mem_filter.2
      ⟨(finite_bounded_int_mv_polynomials _ _).mem_toFinset.2 (effective_form_bound_mono (hGE _ hr) h_loc_24104), h_loc_107⟩
    have h_loc_12348 : Φ = algebraMap _ V.K (∏ H ∈ S, aeval (fun l => s (T l)) H) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun H _ => ?_
      rw [map_polynomial_substitution]
      simp only [hs]
    have hq : ψ (aeval (fun l => s (T l)) H) = 0 := by
      rw [map_polynomial_substitution]
      simp only [uniform_points_of_torsion_orbit_sum]
      exact h_loc_9833
    have hQ : ¬ IsUnit (∏ H ∈ S, aeval (fun l => s (T l)) H) := fun hu =>
      ((isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ h_mem_412) hu).map ψ).ne_zero hq
    apply hQ
    refine isUnit_iff_exists_inv.2 ⟨p, inj ?_⟩
    rw [map_mul, ← h_loc_12348, hp, mul_inv_cancel₀ hΦ, map_one]
  · beta_reduce at hle
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      have h₁ : 1 < (n : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hn
      have h₂ : (n : ℝ) ≤ g + 1 := by exact_mod_cast (by omega : n ≤ g + 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hh : 0 ≤ Height.logHeight y / finrank k F :=
      div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    have h_mem_2016 : (G (g + finrank k F) : ℝ) ≤ E := by exact_mod_cast hGE _ hr
    have := mul_le_mul_of_nonneg_right (add_le_add_left hε' (a : ℝ)) hh
    linarith

end w_arith.V.SchemeSetting_1
