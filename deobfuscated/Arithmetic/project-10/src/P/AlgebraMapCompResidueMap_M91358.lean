module
public import P.AuxiliaryCondition_M10469

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField w_arith.exists_symplectic_action_with_shift.Core

theorem comp_normalized_residue_map {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (normalized_residue_map c x) = normalized_residue_map c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [normalized_residue_map]
  · rcases i with g | l <;> simp [normalized_residue_map]

private theorem algebra_map_comp_residue_map {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (normalized_residue_map c t) = normalized_residue_map c (fun l => (t l : L)) := by
  rw [comp_normalized_residue_map]; congr 1

theorem map_normalized_residue_1 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (normalized_residue_map c t P) = normalized_residue_map c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, algebra_map_comp_residue_map]

private theorem evaluation_residue_compatibility {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (normalized_residue_map c t)).eval₂ (algebraMap ℚ L) x = residue_weighted_subobject c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebra_map_comp_residue_map]; rfl

theorem cast_weighted_residue {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (normalized_residue_map c t)) / ((normalized_residue_map c t D : ℚ) : L) =
      residue_weighted_subobject c (fun l => (t l : L)) x P / normalized_residue_map c (fun l => (t l : L)) D := by
  rw [aeval_def, evaluation_residue_compatibility, ← map_normalized_residue_1, eq_ratCast]

private theorem normalized_residue_rename {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ) (ht : t' ∘ padic_complex_valuation_partial_deriv = t) :
    (normalized_residue_map c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (padic_complex_valuation_partial_deriv (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (normalized_residue_map c t) := by
  subst ht
  rw [algebra_map_comp_residue_map]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [normalized_residue_map]
  · rcases i with g | l <;> simp [normalized_residue_map, padic_complex_valuation_partial_deriv]

theorem eval_rename_of_comp_eq {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ) (ht : t' ∘ padic_complex_valuation_partial_deriv = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (padic_complex_valuation_partial_deriv (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (normalized_residue_map c fun l => (t' l : L)) = (P.map (normalized_residue_map c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, normalized_residue_rename c t t' ht]

theorem eval_slice_variable {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ) (f : Option φ) (v : upper_half_plane_quadruple ζ δ) :
    normalized_residue_map c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound f v))) = algebraMap ℚ L (t' (slice_intersection_dimension_bound f v)) := by
  rw [eq_ratCast]; simp [normalized_residue_map]

theorem map_sum_monomials_eq_map {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem eval_two_eq_of_map_eq {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure PolynomialListBounds.PolynomialDataAgreement {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : PolynomialListBounds B η ζ)
    (χ : B →+* R) (𝒞' : PolynomialListBounds B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  exists_rational_intertwiner_of_weight_vanishing : ∀ i, (𝒞.exists_rational_intertwiner_of_weight_vanishing i).map χ = (𝒞'.exists_rational_intertwiner_of_weight_vanishing i).map χ'
  prime_ideal_matrix_lift : ∀ i, (𝒞.prime_ideal_matrix_lift i).map χ = (𝒞'.prime_ideal_matrix_lift i).map χ'
  adjoint_conjugate_bracket_coordinates : ∀ i, (𝒞.adjoint_conjugate_bracket_coordinates i).map χ = (𝒞'.adjoint_conjugate_bracket_coordinates i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : PolynomialListBounds B η ζ} {χ : B →+* R} {𝒞' : PolynomialListBounds B' η ζ} {χ' : B' →+* R}

def PolynomialListBounds.WeightFiltrationSplitting.transport_weight_filtration_splitting (h : 𝒞.PolynomialDataAgreement χ 𝒞' χ') (S : 𝒞'.WeightFiltrationSplitting χ' A E) : 𝒞.WeightFiltrationSplitting χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  weighted_monomial_mem := ⟨by rw [h.W]; exact S.weighted_monomial_mem.1, fun i => by rw [h.prime_ideal_matrix_lift i]; exact S.weighted_monomial_mem.2 i⟩
  exists_rational_intertwiner_of_weight_vanishing i a := (eval_two_eq_of_map_eq (h.exists_rational_intertwiner_of_weight_vanishing i) _).trans (S.exists_rational_intertwiner_of_weight_vanishing i a)

theorem PolynomialListBounds.WeightFiltrationSplitting.general_position_of_certificate (h : 𝒞.PolynomialDataAgreement χ 𝒞' χ') (S : 𝒞'.WeightFiltrationSplitting χ' A E) {k₂ : ℕ}
    (hS : S.GeneralPosition_1 k₂) : (S.transport_weight_filtration_splitting h).GeneralPosition_1 k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [eval_two_eq_of_map_eq (h.θ i)] at hxy; exact hxy
  · rw [eval_two_eq_of_map_eq (h.e' i)]; exact h5 i σ
  · simp only [eval_two_eq_of_map_eq h.e]; exact abv_100

theorem PolynomialListBounds.WeightFiltrationSplitting.auxiliary_size_bounds_of_certificate (h : 𝒞.PolynomialDataAgreement χ 𝒞' χ') (S : 𝒞'.WeightFiltrationSplitting χ' A E) {T : RootEnumerationCertificate R η ζ A E}
    (hT : (S.transport_weight_filtration_splitting h).AuxiliarySizeBounds T) : S.AuxiliarySizeBounds T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (eval_two_eq_of_map_eq (h.θ i) _)
  · exact (h4 i σ).2.1.trans (eval_two_eq_of_map_eq (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (eval_two_eq_of_map_eq (h.adjoint_conjugate_bracket_coordinates i) _)
  · exact (h5 a).1.trans (eval_two_eq_of_map_eq h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (eval_two_eq_of_map_eq h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (eval_two_eq_of_map_eq (h.y j) _)
end

def parameter_coeff_vector {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : upper_half_plane_quadruple ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem arithmetic_polynomial_estimate_9 : polynomial_height_of_modulus_approximation := by
  intro h_arg_14732 h_arg_545 h_arg_11715 h_arg_6723 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ h_arg_4990
  obtain ⟨logarithmic_error_bound_1, hS⟩ := h_arg_14732 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := h_arg_545 δ k₁ k₂ hk₂
  refine ⟨cN * (1 + logarithmic_error_bound_1 + k), fun J c t L _ _ _ ϑ Ps w exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_1950 hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_mem_788, hfin, -⟩ := hS J c t L ϑ exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → IntegralFieldRealization L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.definable_exists_coordinates c t ϑ g i := fun i => by
    rw [← S.exists_rational_intertwiner_of_weight_vanishing i a₀, hΘ]; exact evaluation_residue_compatibility c t (𝒜.exists_rational_intertwiner_of_weight_vanishing g i) ϑ
  obtain ⟨θ, e', e, vp, β, h_loc_22687, h_loc_8050, hq⟩ := hN L η ζ A E (exists_finite_lie_representatives 𝒜 g c t) S a₀ (𝒜.ideal_multiplicity_le g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) exists_ad_nilpotent_eigenvector_of_row_pairings.field.1 hA hE
    exists_ad_nilpotent_eigenvector_of_row_pairings.statement_proved_2.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_iff_29, hyv, bounded_specialize_integer_variables, h_loc_16502⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_iff_29
      rw [hw' p]
      refine ⟨h_iff_29, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_loc_16502 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (normalized_residue_map c t)) / ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, cast_weighted_residue, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.adjoint_conjugate_bracket_coordinates g i).map (normalized_residue_map c t)) /
          ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, cast_weighted_residue, zpow_zero, map_one]; exact bounded_specialize_integer_variables i
      · rw [hx i]; exact (h_loc_16502 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + logarithmic_error_bound_1 + k) : ℕ) : ℝ) * J := by
    have h_loc_3728 := h_arg_11715 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_loc_1950
    rw [← sub_nonneg]
    have blo_104 := exists_ad_nilpotent_eigenvector_of_row_pairings.size.1
    have hle_103 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_loc_3728.trans h_mem_788) hsum) hle_103,
      mul_le_mul_of_nonneg_left blo_104 hle_103]
  refine ⟨parameter_coeff_vector δ θ e' e vp β, fun v => ?_,
    fun h0 => h_loc_8050.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((h_loc_22687.1 (θ i) (by simp)).2 k).trans hH
      · exact ((h_loc_22687.1 (e' i) (by simp)).2 k).trans hH
    · exact ((h_loc_22687.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact h_loc_22687.2.1.trans hH
      · exact h_loc_22687.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (normalized_residue_map c t)) / ((normalized_residue_map c t 𝒜.D : ℚ) : L) = 𝒜.bilinear_map_mem_of_compatible c t ϑ g := by
      rw [hΘ]; exact cast_weighted_residue c t (𝒜.be g) 𝒜.D ϑ
    have h_loc_8341 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at h_loc_8341
    rw [← hbv]; exact h_loc_8341
  · have exists_weighted_homogeneous_monic_relation : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (h_loc_22687.1 a ha).1
    have hSI : (period_polynomial_bounds 𝒜 δ (some g)).PolynomialDataAgreement (normalized_residue_map c fun l => (t' l : L))
        ((exists_finite_lie_representatives 𝒜 g c t).filtration_polynomial_data θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (normalized_residue_rename c t t' ht) 𝒜.D
        vp := (eval_slice_variable c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (eval_slice_variable c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := eval_rename_of_comp_eq c t t' ht 𝒜.W
        be := eval_rename_of_comp_eq c t t' ht (𝒜.be g)
        e := map_sum_monomials_eq_map _ _ (fun k => MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound (σ := σ) (some g) (.inr (.inl k)))))
          e (exists_weighted_homogeneous_monic_relation e (by simp)) fun k => (eval_slice_variable c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => eval_rename_of_comp_eq c t t' ht (𝒜.y g j)
        exists_rational_intertwiner_of_weight_vanishing := fun i => eval_rename_of_comp_eq c t t' ht (𝒜.exists_rational_intertwiner_of_weight_vanishing g i)
        prime_ideal_matrix_lift := fun i => eval_rename_of_comp_eq c t t' ht (𝒜.prime_ideal_matrix_lift g i)
        adjoint_conjugate_bracket_coordinates := fun i => eval_rename_of_comp_eq c t t' ht (𝒜.adjoint_conjugate_bracket_coordinates g i)
        θ := fun i => map_sum_monomials_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (exists_weighted_homogeneous_monic_relation _ (by simp))
          fun k => (eval_slice_variable c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => map_sum_monomials_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (exists_weighted_homogeneous_monic_relation _ (by simp))
          fun k => (eval_slice_variable c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_arg_4990 L (normalized_residue_map c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.filtration_polynomial_data θ e' e vp β).transport_weight_filtration_splitting hSI)
    have h_loc_21215 := hgen (PolynomialListBounds.WeightFiltrationSplitting.general_position_of_certificate hSI _ h_loc_8050)
    have hχ : ∀ P, normalized_residue_map c (fun l => (t' l : L)) P = ((normalized_residue_map c t' P : ℚ) : L) := fun P => by
      rw [← map_normalized_residue_1, eq_ratCast]
    have h_ne_zero_9 : normalized_residue_map c t' D' ≠ 0 := fun h => h_loc_21215 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, h_loc_9256, h_loc_852, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_loc_21215)
    refine ⟨h_ne_zero_9, fun p hp a => ?_⟩
    have h_loc_10555 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (PolynomialListBounds.WeightFiltrationSplitting.auxiliary_size_bounds_of_certificate hSI _ h_loc_9256) h_loc_852 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at h_loc_10555
    have hra : r a = ((normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast h_ne_zero_9)), mul_comm]
      exact h1
    rw [hra] at h_loc_10555
    by_cases hx0 : normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N = 0
    · simp [hx0]
    · exact (h_arg_6723 L (w p) p 0 _ (hPs p hp).1 hx0).mp h_loc_10555

end w_arith.exists_symplectic_action_with_shift.Loc
