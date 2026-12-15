import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsMonicDivisionDegreeBound_M21288
import P.OneLeValuationOfIntegralRatios_M96264
set_option autoImplicit false

namespace UniformPoints_1.FieldArithmetic_3
section
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set Filter UniformBounds_1

theorem frames {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Finite ι] (D : σ → Derivation k K K)
    {m : ℕ} (hm : 0 < m) (g : ι → K) (i₀ : ι) (h0 : g i₀ ≠ 0) (h : ∀ i O, Over k O → EtaleSolution D O m (g i) 1) :
    ∃ U : Finset (σ → K), (∀ u ∈ U, eval_complexity_bound D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧ ∀ O : ValuationSubring K, Over k O →
      ∃ u ∈ U, (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / eval_complexity_bound D u ^ m ∈ O := by
  classical
  obtain ⟨U, hU⟩ := ValuedFieldExtensions_3.Val.exists_finite_valuation_cover_2 (k := k) (fun (u : σ → K) (O : ValuationSubring K) => (eval_complexity_bound D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧
    (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / eval_complexity_bound D u ^ m ∈ O) fun O hO => by
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i₁, h1⟩ := Finite.exists_max fun i => O.valuation (g i)
      obtain ⟨u, hu, hg⟩ := h i₁ O hO
      rw [one_mul] at hg
      let u' : σ → K := fun j => if O.valuation (u j) = 1 then u j else 1 + u j
      have e : eval_complexity_bound D u' = eval_complexity_bound D u := congrArg Matrix.det (Matrix.ext fun a b => by
        simp only [Matrix.of_apply, u']
        split_ifs <;> simp)
      have v : ∀ j, O.valuation (u' j) = 1 := fun j => by
        simp only [u']
        split_ifs with hj
        · exact hj
        · exact O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hu j)) hj)
      have eventually_eq_of_equal_invariants : eval_complexity_bound D u ≠ 0 := fun z => h0 (by
        have := (h1 i₀).trans hg
        rwa [z, map_zero, zero_pow hm.ne', le_zero_iff, map_eq_zero] at this)
      refine ⟨u', range u' ∪ range (fun j => (u' j)⁻¹) ∪ range fun i => g i / eval_complexity_bound D u' ^ m,
        ((finite_range _).union (finite_range _)).union (finite_range _), ?_, fun O' hT => ⟨⟨e ▸ eventually_eq_of_equal_invariants, fun j z => ?_⟩,
          fun j => ⟨hT (.inl (.inl ⟨j, rfl⟩)), hT (.inl (.inr ⟨j, rfl⟩))⟩, fun i => hT (.inr ⟨i, rfl⟩)⟩⟩
      · rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) <;> refine (O.valuation_le_one_iff _).1 ?_
        · exact (v j).le
        · rw [map_inv₀, v j, inv_one]
        · rw [map_div₀, map_pow, e]
          exact div_le_one_of_le₀ ((h1 i).trans hg) zero_le
      · have := v j
        rw [z, map_zero] at this
        exact zero_ne_one this
  refine ⟨U.filter fun u => eval_complexity_bound D u ≠ 0 ∧ ∀ j, u j ≠ 0, fun u hu => (Finset.mem_filter.1 hu).2, fun O hO => ?_⟩
  obtain ⟨u, hu, h1, h2⟩ := hU O hO
  exact ⟨u, Finset.mem_filter.2 ⟨hu, h1⟩, h2⟩

theorem log_derivative_matrix_det {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (D : Fin n → Derivation k L L) (u : Fin n → L) :
    SmoothHypersurfaces_1.EffectiveForm_1.exists_section_derivative_matrix u (fun a i => D a (u i)) = (∏ i, (u i)⁻¹) * eval_complexity_bound D u := by
  rw [eval_complexity_bound, ← Matrix.det_mul_row]
  exact congrArg Matrix.det (Matrix.ext fun a b => div_eq_inv_mul _ _)

theorem g_of_lefschetz_and_symmetric_operators {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ} {D : Fin n → Derivation k L L} {g : L} (h : Regular_1 D m g) :
    PairedRepresentationBounds D m (fun _ => 1) g := fun O d => by
  obtain ⟨a, u, rfl⟩ := h O d.1 d.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [map_mul, map_pow]
  exact mul_le_mul' (O.valuation_le_one a) le_rfl
end

theorem exists_equivariant_coordinate_algebra (algebraic_descent_of_valuation_tests : UniformBounds_1.valuation_extension_hypothesis_7) (sz : SmoothHypersurfaces_1.EffectiveForm_1.Sized_1) (cc : SmoothHypersurfaces_1.EffectiveForm_1.eventual_polynomial_bounds_of_valuation_test) : UniformPoints_1.complex_span_of_rational_vectors := by
  rintro E W _ _ ⟨fg, p, z, D, m, g, tb, du, m0, symmetric_shear_conjugation, tendsto_inv_pow_at_top_zero, r1⟩ eta_100
  refine tb.isEmpty_iff_isAlgebraic.1 ⟨fun i₀ => ?_⟩
  have h_loc_1751 : ∀ a b, D a (z b) = if a = b then 1 else 0 := fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply
  have z0 : ∀ a, z a ≠ 0 := tb.1.ne_zero
  obtain ⟨U, hU, hO⟩ := frames D m0 (fun i : Option (Fin p) => g * i.elim 1 z) none (mul_ne_zero symmetric_shear_conjugation one_ne_zero) fun i O o =>
    algebraic_descent_of_valuation_tests ℚ W fg (Fin p) z D ⟨fg, tb, h_loc_1751⟩ m m0 _ (g_of_lefschetz_and_symmetric_operators (by cases i; exacts [(mul_one g).symm ▸ tendsto_inv_pow_at_top_zero, r1 _])) O o
  obtain ⟨c, u, -, exists_uniform_power_eq⟩ := U.finite_toSet.fin_param
  have mu := fun j => hU (u j) (exists_uniform_power_eq.le ⟨j, rfl⟩)
  have e1 := Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i =>
    ((sz (Fin p) W z (u j i)).2 (tb.isAlgebraic_field.isAlgebraic _)).2 D h_loc_1751
  have e2 := cc Unit _ W c (fun _ => 0) (fun j => SmoothHypersurfaces_1.EffectiveForm_1.exi_138 (SmoothHypersurfaces_1.EffectiveForm_1.exists_section_derivative_matrix (u j) (fun a i => D a (u j i)) ^ m / g) z (u j) 1) (fun _ _ => 0)
    fun O o _ => by
      obtain ⟨_, mv, a, b⟩ := hO O o
      obtain ⟨j, rfl⟩ := exists_uniform_power_eq.ge mv
      refine ⟨j, fun k _ => ?_⟩
      rw [log_derivative_matrix_det]
      exact ValuedExtension.one_le_valuation_of_integral_ratios (mu j).2 (mu j).1 symmetric_shear_conjugation z0 a b k
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (Filter.eventually_ge_atTop (p + c + m))).exists
  exact eta_100 b m p c z u g ⟨i₀.pos, by omega, by omega, by omega, fun P _ => ValuedExtension.exists_embedding_transcendental_image tb.1 P, symmetric_shear_conjugation, z0, fun j a i => D a (u j i),
    fun j => ⟨(log_derivative_matrix_det D (u j)).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((mu j).2 i)) (mu j).1), h1 j⟩, h2⟩

end UniformPoints_1.FieldArithmetic_3
