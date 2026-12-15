import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace is_valuation_restriction

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem atlas_invariant_under_adjoint {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) : M.Pol_101 (S.adj_100 β) = M.Pol_101 β := by
  ext a
  simp only [AnalyticLocalSection.Pol_101, AnalyticLocalSection.Over, Set.mem_ofPred_eq, S.pointwise_refl_eq_1]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem adjoint_mem_iff {S : FiniteFieldFamily L} (β : S.monodromy_comparison_condition) : S.adj_100 β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast := by
  simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.pointwise_refl_eq_1]
  exact ne_comm

theorem mem_or_adjoint_mem_iff {S : FiniteFieldFamily L} (P : Finset S.monodromy_comparison_condition) (β : S.monodromy_comparison_condition) :
    (S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P) ↔ (β ∈ P ∨ S.adj_100 β ∈ P) := by
  rw [S.pointwise_refl_eq_1, or_comm]

theorem span_pair_eq_of_linear_combination {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (matrix_comparison_of_local_data : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ matrix_comparison_of_local_data, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact smul_mem_integral_differential_span hk (add_mem (smul_mem_integral_differential_span hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (smul_mem_integral_differential_span hk' (Submodule.subset_span (by simp)))
      (smul_mem_integral_differential_span hr (Submodule.subset_span (by simp)))

theorem coordinate_basis_range_criterion {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (ValuedLinearData Ω F ρ)} (V : ValuationSubring F)
    (hV : PolynomialTraceRealization b V) (hc : ∀ i ∈ d, i.c = 1)
    (uniform_points_of_dehomogenization : (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (eva_108 : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' exists_ball_differentiable_scaled_chart b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have h_loc_6107 : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ exists_ball_differentiable_scaled_chart b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [uniform_points_of_dehomogenization]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ exists_ball_differentiable_scaled_chart b d, ∀ j, b (v j) ≤ 1 := by
    intro v wed_100 j
    obtain ⟨i, hi⟩ := eva_108
    have hv' := wed_100 i hi
    rw [hc i hi, one_smul] at hv'
    clear wed_100
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [uniform_points_of_dehomogenization] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have height_linear_forms_le : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have h_loc_19283 : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [height_linear_forms_le e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact smul_mem_integral_differential_span (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, h_loc_6107 j, by simp only [h_loc_19283]⟩

theorem weight_shift_relation {S : FiniteFieldFamily L} {ρ : ℕ} (X : Frame Ω F) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition)
    (lam : S.monodromy_comparison_condition → Fin ρ → F) (io : S.monodromy_comparison_condition → Fin ρ) (β : S.monodromy_comparison_condition) (u : F)
    (h_loc_18270 : ∀ j, lam (S.adj_100 β) j = lam β j +
      if (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.adj_100 β)) else 0)
    (hx : indexed_univariate_polynomial M P β ≠ 0) (hy : indexed_univariate_polynomial M P (S.adj_100 β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.adj_100 β) ≠ 0) :
    u • exists_uniform_exponent_for_matrix_coefficients X M P lam (S.adj_100 β) = (M.gen X β / M.gen X (S.adj_100 β)) •
      ((indexed_univariate_polynomial M P (S.adj_100 β) / indexed_univariate_polynomial M P β) • (u • exists_uniform_exponent_for_matrix_coefficients X M P lam β) +
        (u / indexed_univariate_polynomial M P β) • up F (if β ∈ P ∨ S.adj_100 β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.adj_100 β ∈ P
  · have e1 : indexed_univariate_polynomial M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : indexed_univariate_polynomial M P (S.adj_100 β) = M.par (S.adj_100 β) := ite_eq_left_of_eq_true _ _ (eq_true ((mem_or_adjoint_mem_iff P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [exists_uniform_exponent_for_matrix_coefficients, up, h_loc_18270, hc, e1, e2]
        field_simp
      · simp [exists_uniform_exponent_for_matrix_coefficients, up, h_loc_18270, hc, hj, e1, e2]
        field_simp
    · simp [exists_uniform_exponent_for_matrix_coefficients, up, e1, e2]
      field_simp
  · have e1 : indexed_univariate_polynomial M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : indexed_univariate_polynomial M P (S.adj_100 β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (mem_or_adjoint_mem_iff P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [exists_uniform_exponent_for_matrix_coefficients, up, h_loc_18270, hc, e1, e2]
      field_simp
    · simp [exists_uniform_exponent_for_matrix_coefficients, up, e1, e2]
      field_simp

theorem transfer_of_surjective_reindexing {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end is_valuation_restriction

theorem intermediate_valuation_descent_holds : intermediate_valuation_descent := by
  intro k transcendence_basis_specialization_step hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have orbit_height := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.Pol_101 β, a ∈ V) → indexed_univariate_polynomial M P (S.adj_100 β) / indexed_univariate_polynomial M P β ∈ V → InvariantPairApproximation t E b.1 d V := by
    intro β hO hr
    have h_loc_12522 : ∀ a ∈ M.Pol_101 (S.adj_100 β), a ∈ V := by
      rw [is_valuation_restriction.atlas_invariant_under_adjoint]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have h_loc_1365 := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.adj_100 β) V h_loc_12522
    have hlo_166 : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => hlo_166 (by rw [← hcan, h, zero_mul])
    have height_cons_one_le_sum : V.valuation (M.gen E.X β) ≠ 0 := fun h => hlo_166 (by rw [← hcan, h]; simp)
    have h_ne_zero_1212 : V.valuation (M.gen E.X (S.adj_100 β)) ≠ 0 := fun h => hlo_166 (by rw [← h_loc_1365, h]; simp)
    have h_loc_1475 : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.adj_100 β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans h_loc_1365.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => height_cons_one_le_sum (by rw [h, map_zero])
    have h_ne_zero_260 : M.gen E.X (S.adj_100 β) ≠ 0 := fun h => h_ne_zero_1212 (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.adj_100 β)) = 1 := by
      rw [map_div₀, h_loc_1475, div_self h_ne_zero_1212]
    have h_mem_1124 : M.gen E.X β / M.gen E.X (S.adj_100 β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have h_mem_1516 : (M.gen E.X β / M.gen E.X (S.adj_100 β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : indexed_univariate_polynomial M P β ≠ 0 ∧ indexed_univariate_polynomial M P (S.adj_100 β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.adj_100 β ∈ P
      · have hn : β ∈ S.filtration_data_of_injective_cast :=
          hc.elim (fun h => hP.sub h) fun h => (is_valuation_restriction.adjoint_mem_iff β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (orbit_height.par β).2.2 hn
        have hpp : M.par β * M.par (S.adj_100 β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : indexed_univariate_polynomial M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : indexed_univariate_polynomial M P (S.adj_100 β) = M.par (S.adj_100 β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((is_valuation_restriction.mem_or_adjoint_mem_iff P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : indexed_univariate_polynomial M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : indexed_univariate_polynomial M P (S.adj_100 β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (is_valuation_restriction.mem_or_adjoint_mem_iff P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : indexed_univariate_polynomial M P β ∈ V := by
      unfold indexed_univariate_polynomial
      split_ifs
      · exact hO _ (orbit_height.par β).1
      · exact V.one_mem
    have hrel := is_valuation_restriction.weight_shift_relation E.X M P lam io β (G β) (hF.jump_1 β) hxy.1 hxy.2 hg0 h_ne_zero_260
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ exists_ball_differentiable_scaled_chart b.1 d := fun j i hi => by
      rw [hd.exists_uniformization_lattice.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.exists_uniformization_lattice.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, indexed_univariate_polynomial M P β, (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β).2, hG.exists_finite_bihomogeneous_relations.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.adj_100 β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [exists_uniform_exponent_for_matrix_coefficients, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.exists_finite_bihomogeneous_relations.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.adj_100 β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.exists_uniformization_lattice.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        is_valuation_restriction.coordinate_basis_range_criterion V hV hd.exists_uniformization_lattice.1 hd.exists_uniformization_lattice.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, is_valuation_restriction.span_pair_eq_of_linear_combination V h_mem_1124 h_mem_1516 (div_ne_zero hg0 h_ne_zero_260) hr hrel]
    · simp only [exists_uniform_exponent_for_matrix_coefficients, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [exists_ring_maps_with_nilpotent_images, ← hcan, map_mul, map_mul, map_div₀]
      exact is_valuation_restriction.transfer_of_surjective_reindexing _ _ _ _ height_cons_one_le_sum
  obtain ⟨β, hβ⟩ := transcendence_basis_specialization_step.centre L Ω F t hB E.X b S M orbit_height.pre V hV
  rcases V.mem_or_inv_mem (indexed_univariate_polynomial M P (S.adj_100 β) / indexed_univariate_polynomial M P β) with h | h
  · exact key β hβ h
  · refine key (S.adj_100 β) (by rw [is_valuation_restriction.atlas_invariant_under_adjoint]; exact hβ) ?_
    rwa [S.pointwise_refl_eq_1, ← inv_div]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
