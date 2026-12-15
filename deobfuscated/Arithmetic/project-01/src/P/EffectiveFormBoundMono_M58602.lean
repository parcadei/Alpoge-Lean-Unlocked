module
public import P.PrimitiveElementPresentation_M09767

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
open MvPolynomial w_arith.V.EffectiveForm_1
open scoped Nat

section Helpers
variable {ι : Type}

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem ideal_mem_of_nsmul {Λ : Type} [Field Λ] {I : Ideal (MvPolynomial ι Λ)} {n : ℕ} (hn : (n : Λ) ≠ 0)
    {y : MvPolynomial ι Λ} (hy : n • y ∈ I) : y ∈ I := by
  have hC : (n : MvPolynomial ι Λ) = C (n : Λ) := (map_natCast C n).symm
  have h : y = C (n : Λ)⁻¹ * (n • y) := by
    rw [nsmul_eq_mul, hC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  exact I.mul_mem_left _ hy

theorem aeval_map_integer_coefficients {K : Type} [Field K] [CharZero K] (w : ι → K) (F : MvPolynomial ι ℤ) :
    aeval w (map_int_coefficients ℚ F) = aeval w F := by
  rw [map_int_coefficients, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]

theorem map_span_integer_polynomials (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ) :
    (Ideal.span (Set.range f)).map (map_int_coefficients Λ) = ideal_of_integer_polynomials Λ f := by
  rw [Ideal.map_span, ideal_of_integer_polynomials, ← Set.range_comp]
  rfl

theorem map_ideal_of_cleared_denominators {Λ κ : Type} [Field Λ] (I : Ideal (MvPolynomial ι ℤ)) (f : κ → MvPolynomial ι ℤ)
    (N : ℕ) (hf : ∀ j, f j ∈ I) (hI : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f))
    (hN : (N : Λ) ≠ 0) : I.map (map_int_coefficients Λ) = ideal_of_integer_polynomials Λ f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hI F hF
    have h := Ideal.mem_map_of_mem (map_int_coefficients Λ) ha
    rw [map_span_integer_polynomials, map_nsmul] at h
    exact Ideal.mem_comap.mpr (ideal_mem_of_nsmul (by rw [Nat.cast_pow]; exact pow_ne_zero a hN) h)
  · rw [← map_span_integer_polynomials]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))

theorem exists_positive_common_denominator (F : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F' : MvPolynomial ι ℤ), 0 < d ∧ map_int_coefficients ℚ F' = (d : MvPolynomial ι ℚ) * F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m q =>
    refine ⟨q.den, monomial m q.num, q.den_pos, ?_⟩
    rw [map_int_coefficients, map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨d₁, F₁', hd₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂', hd₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, (d₂ : MvPolynomial ι ℤ) * F₁' + (d₁ : MvPolynomial ι ℤ) * F₂', Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem witt_constraints_base_change {K : Type} [Field K] [CharZero K] (w : ι → K) :
    RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) = (witt_constraint_polynomials w).map (map_int_coefficients ℚ) := by
  apply le_antisymm
  · intro F hF
    obtain ⟨d, F', hd, e⟩ := exists_positive_common_denominator F
    have hF' : F' ∈ witt_constraint_polynomials w := by
      refine RingHom.mem_ker.mpr ?_
      rw [← aeval_map_integer_coefficients, e, map_mul, RingHom.mem_ker.mp hF, mul_zero]
    have h := Ideal.mem_map_of_mem (map_int_coefficients ℚ) hF'
    rw [e, ← nsmul_eq_mul] at h
    exact ideal_mem_of_nsmul (Nat.cast_ne_zero.mpr hd.ne') h
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [aeval_map_integer_coefficients]
    exact RingHom.mem_ker.mp hF

theorem integer_ideal_insert_eq_sup (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ)
    (h₀ : MvPolynomial ι ℤ) :
    ideal_of_integer_polynomials Λ (Sum.elim f fun _ : Unit => h₀) = ideal_of_integer_polynomials Λ f ⊔ Ideal.span {map_int_coefficients Λ h₀} := by
  have e : (fun j => map_int_coefficients Λ (Sum.elim f (fun _ : Unit => h₀) j)) =
      Sum.elim (fun j => map_int_coefficients Λ (f j)) (fun _ : Unit => map_int_coefficients Λ h₀) := by
    funext j
    cases j <;> rfl
  unfold ideal_of_integer_polynomials
  rw [e, Set.Sum.elim_range, Set.range_const, Ideal.span_union]

theorem simple_root_ideal_criterion {k : Type} [Field k] (A : Ideal (MvPolynomial ι k)) (U H : MvPolynomial ι k) (ω : k)
    (c : Polynomial k) (hA : ∀ x, H * x ∈ A → x ∈ A) (hcU : Polynomial.aeval U c ∈ A) (h_loc_20839 : c.IsRoot ω)
    (hc' : (Polynomial.derivative c).eval ω ≠ 0) (x : MvPolynomial ι k)
    (hx : H * x ∈ A ⊔ Ideal.span {U - C ω}) : x ∈ A ⊔ Ideal.span {U - C ω} := by
  obtain ⟨r, rfl⟩ : ∃ r, (Polynomial.X - Polynomial.C ω) * r = c :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr h_loc_20839⟩
  have h_ne_zero_793 : r.eval ω ≠ 0 := by simpa [Polynomial.derivative_mul] using hc'
  have h_loc_5218 : Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) = (U - C ω) * Polynomial.aeval U r := by
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff : Polynomial.aeval U r - C (r.eval ω) ∈ Ideal.span {U - C ω} := by
    rw [Ideal.mem_span_singleton]
    have h := map_dvd (Polynomial.aeval U) (Polynomial.X_sub_C_dvd_sub_C_eval (a := ω) (p := r))
    simpa [MvPolynomial.algebraMap_eq] using h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hxr : x * Polynomial.aeval U r ∈ A := by
    apply hA
    have e : H * (x * Polynomial.aeval U r) =
        a * Polynomial.aeval U r + y * Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) := by
      linear_combination (-(Polynomial.aeval U r)) * hab - y * h_loc_5218
    rw [e]
    exact A.add_mem (A.mul_mem_right _ ha) (A.mul_mem_left _ hcU)
  have h_loc_3471 : C (r.eval ω) * x ∈ A ⊔ Ideal.span {U - C ω} := by
    have e : C (r.eval ω) * x = x * Polynomial.aeval U r - x * (Polynomial.aeval U r - C (r.eval ω)) := by
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hxr) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hdiff))
  have e : x = C (r.eval ω)⁻¹ * (C (r.eval ω) * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h_ne_zero_793, map_one, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ h_loc_3471

end Helpers

theorem siegel_family_polynomial_bound (G : ℕ → ℕ) (hG : Num_100 G) (hL : polynomial_jet_compatibility G) (hR : RankOneRootRelations G) (E : FinitelyIndexedField) (g s : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.Inv_100 g w) (hs : G g + g + 2 ≤ s) (c : Polynomial ℤ)
    (hc : Polynomial.aeval (aeval w u) c = 0) (h₀ h' : MvPolynomial ι ℤ) (hh₀ : Bounded_1 s h₀) (hh' : Bounded_1 s h')
    (hreg : ∀ x : MvPolynomial ι ℚ, map_int_coefficients ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {map_int_coefficients ℚ h₀} →
      x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {map_int_coefficients ℚ h₀})
    (k : Type) [Field k] (ω : k) (hk : ((G s)! : k) ≠ 0) (h_loc_20839 : Polynomial.aeval ω c = 0)
    (hc' : Polynomial.aeval ω (Polynomial.derivative c) ≠ 0) (x : MvPolynomial ι k)
    (hx : map_int_coefficients k h' * x ∈ exists_nearby_value_with_bounded_finset w u ω ⊔ Ideal.span {map_int_coefficients k h₀}) :
    x ∈ exists_nearby_value_with_bounded_finset w u ω ⊔ Ideal.span {map_int_coefficients k h₀} := by
  obtain ⟨f, hf, hgen⟩ := hR E g ι w hw
  have hgs : G g ≤ G s := hG.1 (by omega)
  have h_le_422 : ((G g)! : k) ≠ 0 := by
    intro h0
    apply hk
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hgs
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have hQ : ((G g)! : ℚ) ≠ 0 := by positivity
  have complex_auxiliary_function_1 : RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) = ideal_of_integer_polynomials ℚ f := by
    rw [witt_constraints_base_change, map_ideal_of_cleared_denominators _ f _ (fun j => (hf j).1) hgen hQ]
  have prime_bound_of_valuation_reduction : (witt_constraint_polynomials w).map (map_int_coefficients k) = ideal_of_integer_polynomials k f :=
    map_ideal_of_cleared_denominators _ f _ (fun j => (hf j).1) hgen h_le_422
  have hcard : Fintype.card ι + Fintype.card (Fin (G g) ⊕ Unit) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hw.2.1
    omega
  have noe_100 : ∀ j, Bounded_1 s (Sum.elim f (fun _ : Unit => h₀) j) := by
    rintro (j | _)
    · exact effective_form_bound_mono (by omega) (hf j).2
    · exact hh₀
  have h_loc_6825 := hL.2.2.2.2.2.2.1 s ι (Fin (G g) ⊕ Unit) (Sum.elim f fun _ : Unit => h₀) h' hcard noe_100 hh'
    (by rw [integer_ideal_insert_eq_sup, ← complex_auxiliary_function_1]; exact hreg) k (isUnit_iff_ne_zero.mpr hk)
  rw [integer_ideal_insert_eq_sup, ← prime_bound_of_valuation_reduction] at h_loc_6825
  rw [exists_nearby_value_with_bounded_finset, sup_right_comm] at hx ⊢
  have hrel : Polynomial.aeval u c ∈ witt_constraint_polynomials w :=
    RingHom.mem_ker.mpr (by rw [← Polynomial.aeval_algHom_apply]; exact hc)
  have hcU : Polynomial.aeval (map_int_coefficients k u) (c.map (algebraMap ℤ k)) ∈
      (witt_constraint_polynomials w).map (map_int_coefficients k) ⊔ Ideal.span {map_int_coefficients k h₀} := by
    apply Ideal.mem_sup_left
    have e : Polynomial.aeval (map_int_coefficients k u) (c.map (algebraMap ℤ k)) = map_int_coefficients k (Polynomial.aeval u c) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hrel
  refine simple_root_ideal_criterion _ _ _ ω _ h_loc_6825 hcU ?_ ?_ x hx
  · show Polynomial.eval ω (c.map (algebraMap ℤ k)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact h_loc_20839
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hc'

theorem fraction_mem_rat_adjoin {K ι : Type} [Field K] [CharZero K] (w : ι → K) (h h' : MvPolynomial ι ℤ)
    (hh : aeval w h ≠ 0)
    (H : ∀ x ∈ rat_adjoin_range w, aeval w h' * x / aeval w h ∈ rat_adjoin_range w → x / aeval w h ∈ rat_adjoin_range w)
    (x : MvPolynomial ι ℚ)
    (hx : map_int_coefficients ℚ h' * x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {map_int_coefficients ℚ h}) :
    x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {map_int_coefficients ℚ h} := by
  have key : ∀ F P : MvPolynomial ι ℚ, F ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {P} ↔
      ∃ y : MvPolynomial ι ℚ, aeval w F = aeval w P * aeval w y := by
    intro F P
    constructor
    · intro hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hF
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨y, ?_⟩
      rw [map_add, RingHom.mem_ker.mp ha, map_mul]
      ring
    · rintro ⟨y, hy⟩
      have e : F = (F - P * y) + P * y := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (RingHom.mem_ker.mpr ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_mul, hy, sub_self]
  have hrange : ∀ z, z ∈ rat_adjoin_range w ↔ ∃ y : MvPolynomial ι ℚ, aeval w y = z := by
    intro z
    rw [rat_adjoin_range, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  rw [key] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  rw [map_mul, aeval_map_integer_coefficients, aeval_map_integer_coefficients] at hy
  have hxr : aeval w x ∈ rat_adjoin_range w := (hrange _).mpr ⟨x, rfl⟩
  have h1 : aeval w h' * aeval w x / aeval w h ∈ rat_adjoin_range w := by
    rw [hy, mul_div_cancel_left₀ _ hh]
    exact (hrange _).mpr ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (hrange _).mp (H _ hxr h1)
  refine ⟨y', ?_⟩
  rw [aeval_map_integer_coefficients, hy']
  field_simp

end w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
