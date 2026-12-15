module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace is_finite_valuation

private theorem exponent_le_total_degree {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem card_support_le_of_homogeneous {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((exponent_le_total_degree _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (hG : Num_100 G) (hR : Pol_100.is_adapted_family G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : bounded_exceptional_finset d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (h_mem_256 : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, Alg_102 d y (x l)) :
    Alg_102 (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, h_mem_256 α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have com_102 : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have h_loc_5629 : ∀ α ∈ c.support,
      Bounded_1 (1 + m * d) (X (Sum.inr ⟨c.coeff α, h_mem_256 α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (degree_coeff_bound_variable (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, h_mem_256 α⟩)).mul
      (Bounded_1.witt_filtration_finset_prod (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (bounded_var_pow _ _).mono (((exponent_le_total_degree _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : Bounded_1 (1 + m * d + c.support.card) A₀ := Bounded_1.pol_100 _ _ h_loc_5629
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := card_support_le_of_homogeneous c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.weight_lt_of_boundary_bound d
  have h2 : m ≤ G^[1] d := hm.trans (hG.le_iterate_of_growth 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.pow_le_span_bounded_monomials h1 h2
  have h4 : m * d ≤ G^[2] d := hG.mat_101 h2 (hG.le_iterate_of_growth 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.lev_100 h3 h4
  have abv_100 : 1 ≤ G^[3] d := by have := hG.add_le_iterate_succ_of_le_iterate_2 3 d; omega
  have h_loc_9582 : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.lev_100 h5 abv_100
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, Alg_102 (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.le_iterate_of_growth 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.le_iterate_of_growth 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : Quo_100 (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, bounded_of_variable_or_constant _, by simp, by rw [map_one, one_mul, com_102]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end is_finite_valuation

open is_finite_valuation in
theorem number_field_valuation_hypothesis_holds : number_field_valuation_hypothesis_8 := by
  intro G G' blo_104 hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b h_le_4846 polynomial_descent_of_dehomogenization h_loc_9397 hbs h_mem_995
  classical
  have hG : Num_100 G := blo_104.1
  have hR : Pol_100.is_adapted_family G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ : ∃ exi_122, aeval w (q exi_122) ≠ 0 := by
    by_contra h
    push_neg at h
    exact polynomial_descent_of_dehomogenization.local_factor_congruence (by ext l; simpa using h l)
  have hqW : aeval W (q exi_122) ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (hgen.1 _ h)
  have h_ne_zero_246 : ξ exi_122 ≠ 0 := HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1.local_factor_congruence (E := S.E) h_mem_995 hP.2.1 polynomial_descent_of_dehomogenization analytic_polynomial_condition_of_special_linear
  obtain ⟨coordinate_values, h_loc_11991⟩ : ∃ coordinate_values : Fin (S.r + 1) → K, coordinate_values = (ξ exi_122)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', complex_coordinates⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q exi_122))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q exi_122))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have h_loc_24402 : P.BaseChangeCompatibility coordinate_values := h_loc_11991 ▸ hP.2.1.smul (inv_ne_zero h_ne_zero_246)
  have h_loc_7473 : η.BaseChangeCompatibility η' := by
    rw [complex_coordinates]
    exact h_le_4846.smul (inv_ne_zero hqW)
  have hyy' : y.BaseChangeCompatibility y' := by
    rw [hy']
    exact polynomial_descent_of_dehomogenization.smul (inv_ne_zero analytic_polynomial_condition_of_special_linear)
  have h_loc_4874 : coordinate_values exi_122 = 1 := by rw [h_loc_11991, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_ne_zero_246]
  have h_le_4479 : η' exi_122 = 1 := by rw [complex_coordinates]; exact inv_mul_cancel₀ hqW
  have h_loc_16614 : y' exi_122 = 1 := by rw [hy']; exact inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.algebraic_independent_iff_rat _).1 hP.2.2.1
  have h_loc_20789 : ∀ l, Alg_102 (G g) (fun t : T => ξ t) (coordinate_values l) := by
    intro l
    have := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size hR hyT ξ hP.2.2.2 (a := X l) (b := X exi_122) ((degree_coeff_bound_variable l).mono hg1)
      ((degree_coeff_bound_variable exi_122).mono hg1) (by simpa using h_ne_zero_246)
    simpa [h_loc_11991, div_eq_inv_mul] using this
  have hme_102 : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.lev_100 (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using hme_102)
    simpa using this
  obtain ⟨V, s, hV, -, h_loc_3165, h_loc_11894⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) coordinate_values hcard hP.2.2.1 h_loc_20789
  have uniform_points_of_torsion_orbit_sum : ∀ c ∈ s, aeval y' c = 0 :=
    (h_loc_11894 S.E y').2 ((HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing (E := S.E) h_loc_24402 hyy' h_loc_4874 h_loc_16614).1 h_mem_995)
  refine (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing (E := S.E) h_loc_24402 h_loc_7473 h_loc_4874 h_le_4479).2 ((h_loc_11894 Ω η').1 fun c hc => ?_)
  have h_le_8599 : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 hind
  obtain ⟨u, -, valuation_polynomial_data⟩ := h_loc_9397.exists_nonzero_smul_of_common_image h_loc_7473
  have h_loc_5258 : u * b exi_122 = 1 := by
    have := congrFun valuation_polynomial_data exi_122
    rw [h_le_4479, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h_ne_zero_1275 : b exi_122 ≠ 0 := right_ne_zero_of_mul_eq_one h_loc_5258
  have h_loc_24764 : ∀ l, Alg_102 (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size hR h_le_8599 b hbs (a := X l) (b := X exi_122) ((degree_coeff_bound_variable l).mono hg1)
      ((degree_coeff_bound_variable exi_122).mono hg1) (by simpa using h_ne_zero_1275)
    rw [congrFun valuation_polynomial_data l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left h_loc_5258, ← div_eq_inv_mul]
    simpa using this.mono (hG.le_iterate_of_growth 1 (G g))
  have hsize := alg_of_size_normalized_eval hG hR h_le_8599 (d := G^[2] g) (hr.trans (hG.le_iterate_of_growth 2 g))
    (V := V) hV c (h_loc_3165 c hc).1 (h_loc_3165 c hc).2 η' h_loc_24764
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.iterate_le_jump_2 (by have := hG.add_le_iterate_succ_of_le_iterate_2 99 g; omega)).trans (by simpa using blo_104.2 g)
  have exi_115 : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := algebraic_size_of_nonzero_eval (E := S.E) (hgen.1.specializes_adjoin_inverse (q exi_122) analytic_polynomial_condition_of_special_linear)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [exi_115, ← complex_coordinates]; exact hsize) (by rw [exi_115, ← complex_coordinates]; exact h0)
  exact key (by rw [exi_115, ← hy']; exact uniform_points_of_torsion_orbit_sum c hc)

end Corollaries_1.LogCotangent_1
