import P.EtaleSolution_M83949

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial IntermediateFieldIndependence_2 ValuedFieldExtensions_5 SearchHeights_1 NumberFieldAbsoluteValue_3
open ValuedFieldExtensions_5.RingExpr (measure_estimate_of_continuous_graph)
open scoped Classical Pointwise NNReal

namespace ValuationComap_1

theorem algebraic_of_contains_base {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A : IntermediateField ℚ K) (h : ∀ c, algebraMap F K c ∈ A) : Algebra.IsAlgebraic A K := by
  let : Algebra F A := ((algebraMap F K).codRestrict A h).toAlgebra
  have : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := F) A

theorem exists_seq_lift_with_algebraic_extension (x : ℕ → ℂ) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (σ : K →+* ℂ)
    (y : ℕ → K), (∀ u, x u = σ (y u)) ∧ ∀ A : IntermediateField ℚ K, (∀ u, y u ∈ A) → Algebra.IsAlgebraic A K := by
  let F := Subfield.closure (Set.range x)
  have gen : ∀ (K : Type) [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K] (A : IntermediateField ℚ K),
      (∀ u, algebraMap F K ⟨x u, Subfield.subset_closure ⟨u, rfl⟩⟩ ∈ A) → Algebra.IsAlgebraic A K := by
    intro K _ _ _ _ A h
    refine algebraic_of_contains_base (F := F) A fun ⟨c, hc⟩ => ?_
    have : F ≤ (A.toSubfield.comap (algebraMap F K)).map F.subtype := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨_, h u, rfl⟩
    obtain ⟨c', h1, rfl⟩ := this hc
    exact h1
  let σ : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨AlgebraicClosure F, _, inferInstance, inferInstance, σ, _, fun u => (σ.commutes ⟨x u, _⟩).symm,
    gen (AlgebraicClosure F)⟩

theorem iSup_image_univ {K ι : Type} [Fintype ι] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  unfold iSup
  congr 1
  ext t
  simp

theorem pow_le_span_bounded_monomials {K : Type} [Field K] (β : Valuation K ℝ≥0) {S : Finset K} {c : ℝ≥0} (h : ∀ s ∈ S, β s ≤ c) (a : ℕ) :
    ∀ t ∈ S ^ a, β t ≤ c ^ a := by
  induction a with
  | zero => intro t ht; rw [pow_zero, Finset.mem_one] at ht; simp [ht]
  | succ a ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih s hs) (h s' hs')

theorem finite_range_bihomogeneous {K : Type} [Field K] (r : ℕ) (y : ℕ → K) (i j : ℕ) : (Set.range (exists_finite_bihomogeneous_relations r y i j)).Finite := by
  refine (((Set.finite_Iio (4 * r + 2)).image (exists_finite_bihomogeneous_relations r y i j)).insert 0).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : u < 4 * r + 2
  · exact Or.inr ⟨u, hu, rfl⟩
  · left
    unfold exists_finite_bihomogeneous_relations
    split_ifs
    · rw [mat_100, ite_eq_right (by omega), zero_div]
    · rw [truncated_coefficient_eq_zero y (by omega), zero_div]

theorem sta_101 {K k k' : Type} [Field K] [Field k] [Field k'] (σ : K →+* k) (ι : K →+* k') (y : ℕ → K) :
    SamePowerClasses (fun u => σ (y u)) fun u => ι (y u) := by
  intro p
  have h1 : aeval (fun u => σ (y u)) p = σ (aeval y p) := (comp_aeval_apply y σ.toIntAlgHom p).symm
  have h2 : aeval (fun u => ι (y u)) p = ι (aeval y p) := (comp_aeval_apply y ι.toIntAlgHom p).symm
  rw [h1, h2, map_eq_zero σ, map_eq_zero ι]

end ValuationComap_1

open ValuationComap_1 in
theorem intermediate_field_abs_bounds_of_integrality : integral_absolute_value_condition_3 := by
  intro h_loc_3106 hInt hC r m x ⟨⟨i₀, hi₀, hs₀⟩, l₀, hl₀, ht₀⟩
  refine or_iff_not_imp_right.2 fun szp_100 => ?_
  rw [not_not] at szp_100
  obtain ⟨K, _, _, _, σ, y, hy, halg⟩ := exists_seq_lift_with_algebraic_extension (mat_100 r x)
  have hx : ∀ u < 2 * r, x u = σ (y u) := fun u hu => by rw [← hy, mat_100, ite_eq_left hu]
  let S : Finset K := Finset.univ.image fun i : Fin r => y (2 * i)
  let T : Finset K := Finset.univ.image fun i : Fin r => y (2 * i + 1)
  let H : Finset K := Finset.univ.image fun j : Fin (2 * r + 1) => bound_of_adjoint_spectral_condition 1 y j
  have affine_combination_mem_target : ∀ l < r, y (2 * l + 1) ∈ T := fun l hl => Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨f, n, hf, hD⟩ := h_loc_3106 K S T H m (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
    ⟨y (2 * i₀), Finset.mem_image.2 ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩, fun h => hs₀ (by
      rw [hx _ (by omega), h, map_zero])⟩
    ⟨y (2 * l₀ + 1), affine_combination_mem_target _ hl₀, fun h => ht₀ (by rw [hx _ (by omega), h, map_zero])⟩
    (halg _ fun u => by
      by_cases hu : u < 2 * r
      · exact IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨u + 1, by omega⟩, Finset.mem_univ _, rfl⟩))
      · have : y u = 0 := by rw [← map_eq_zero σ, ← hy, mat_100, ite_eq_right hu]
        rw [this]
        exact zero_mem _)
    (fun L Ω _ _ _ t ht ι => by
      have := szp_100 L Ω t ht (fun u => ι (y u)) (by rw [funext hy]; exact sta_101 σ ι y)
      have e (c : Fin r → K) : (fun b : AbsoluteValueExtensionPoint L t => Real.log (RingExpr.supported_on.ana_100 ⟨Ω, ι, measure_estimate_of_continuous_graph b.1⟩ (Finset.univ.image c))) =
          fun b : AbsoluteValueExtensionPoint L t => Real.log (⨆ i, (b.1 (ι (c i)) : ℝ)) :=
        funext fun b => congrArg Real.log (iSup_image_univ (fun a => (b.1 (ι a) : ℝ)) c)
      rw [e, e]
      exact this)
  have key : ∀ p : Fin r × Fin (2 * r + 1) × Fin r, ∃ N, y (2 * p.1) * bound_of_adjoint_spectral_condition 1 y p.2.1 = 0 ∨
      ValuationOperatorBounds N (f * y (2 * p.2.2 + 1) ^ (m * n + 1) / (y (2 * p.1) ^ (m * n) * bound_of_adjoint_spectral_condition 1 y p.2.1 ^ n))
        (exists_finite_bihomogeneous_relations r y p.1 p.2.1) := by
    rintro ⟨i, j, l⟩
    dsimp only
    by_cases h0 : y (2 * i) * bound_of_adjoint_spectral_condition 1 y j = 0
    · exact ⟨0, .inl h0⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have := hInt K (finite_range_bihomogeneous r y i j).toFinset
      (f * y (2 * l + 1) ^ (m * n + 1) / (y (2 * i) ^ (m * n) * bound_of_adjoint_spectral_condition 1 y j ^ n)) fun β hβ hz => by
        have hz' (u) : β (exists_finite_bihomogeneous_relations r y i j u) ≤ 1 := hz _ ((Set.Finite.mem_toFinset _).2 ⟨u, rfl⟩)
        have p1 : 0 < β (y (2 * i)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h1)
        have p2 : 0 < β (bound_of_adjoint_spectral_condition 1 y j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h2)
        have hS : ∀ s ∈ S, β s ≤ β (y (2 * i)) := fun s hs => by
          obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * i')
          rwa [exists_finite_bihomogeneous_relations, ite_eq_left (by omega), mat_100, ite_eq_left (by omega), map_div₀, div_le_one₀ p1] at this
        have hH : ∀ s ∈ H, β s ≤ β (bound_of_adjoint_spectral_condition 1 y j) := fun s hs => by
          obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * j' + 1)
          rwa [exists_finite_bihomogeneous_relations, ite_eq_right (by omega), show (2 * j' + 1) / 2 = (j' : ℕ) by omega, truncated_coefficient_eq y (by omega), map_div₀,
            div_le_one₀ p2] at this
        obtain ⟨t, ht, le⟩ := hD β hβ _
          (Finset.mul_mem_mul (Finset.mem_singleton_self f) (Finset.pow_mem_pow (affine_combination_mem_target l l.2)))
        obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
        rw [map_div₀, map_mul β (_ ^ _), map_pow β (y (2 * i)), map_pow β (bound_of_adjoint_spectral_condition 1 y j), div_le_one₀ (by positivity)]
        rw [map_mul β s] at le
        exact le.trans (mul_le_mul' (pow_le_span_bounded_monomials β hS _ s hs) (pow_le_span_bounded_monomials β hH _ s' hs'))
    rw [Set.Finite.coe_toFinset] at this
    obtain ⟨N, hN⟩ := (hC.ex _ _).1 this
    exact ⟨N, .inr hN⟩
  choose N hN using key
  refine ⟨n, Finset.univ.sup N, polynomial_system_bounds.2 ⟨σ f, (map_ne_zero σ).2 hf, (etale_solution_map_iff σ hC hx).2 fun i hi j hj l hl => ?_⟩⟩
  exact (hN (⟨i, hi⟩, ⟨j, by omega⟩, ⟨l, hl⟩)).imp_right (hC.mono (Finset.le_sup (Finset.mem_univ _)))

end w_arith.EffectiveForm_1
